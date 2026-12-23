"""Shared operation files for the Lean model and the Rust filter.

    python3 scripts/lean_vectors.py          compare the committed answers with a fresh run of the model
    python3 scripts/lean_vectors.py --write  regenerate operation files and answers

`tests/lean_vectors.rs` replays the same files against the Rust implementation
and compares every answer and every occupied slot.
"""
import random, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

root = Path(__file__).resolve().parents[1]
folder = root / "lean" / "vectors"
model = root / "lean" / ".lake" / "build" / "bin" / "zeno_model"

# name: (q, w, r, regime, growth steps, edits per step, top digest bits, delete share)
CASES = {
    "voids-r1":    (6, 4, 1, "fixed",    5, 60, 4, 0.30),
    "widening-r2": (6, 4, 2, "widening", 8, 30, 5, 0.30),
    "counters-r3": (6, 5, 3, "fixed",    9, 60, 2, 0.35),
    "long-r4":     (6, 8, 4, "fixed",    8, 50, 1, 0.30),
    "reverse-r1":  (6, 4, 1, "widening", 5, 50, 5, 0.00),
    "wide-r8":     (6, 6, 8, "widening", 24, 10, 4, 0.30),
    "full-r1":     (6, 4, 1, "fixed",    4, 50, 4, 0.20),
    "full-r2":     (6, 4, 2, "widening", 8, 25, 5, 0.20),
}

def operations(name):
    q, w, r, regime, steps, edits, top, share = CASES[name]
    rng = random.Random(name)
    live = []
    def digest():
        # Few distinct leading and middle bits: long runs, nested voids, duplicates.
        head = rng.getrandbits(top) << (64 - top)
        middle = rng.getrandbits(4) << rng.choice([64 - top - 4, 50, 52, 54])
        return head | middle | (rng.getrandbits(40) if rng.random() < 0.5 else 0)
    yield f"C {q} {w} {r} {regime}"
    for step in range(steps + 1):
        # Load stays below the limit so that both sides grow only when told to.
        room = int(2 ** (q + step / r) * 0.5)
        for edit in range(edits):
            if edit == edits // 2:
                yield "P"
            if live and (rng.random() < share or len(live) >= room):
                yield f"D {live.pop(rng.randrange(len(live))):016x}"
            else:
                h = rng.choice(live) if live and rng.random() < 0.25 else digest()
                live.append(h)
                yield f"I {h:016x}"
            if rng.random() < 0.3:
                h = rng.choice(live) if live and rng.random() < 0.5 else digest()
                yield f"Q {h:016x}"
        yield "P"
        if step < steps:
            yield "G"
    if name.startswith("reverse"):
        # Leave only voids, then delete newest first with checks in between.
        for _ in range(3 * r):
            yield "G"
        yield "P"
        while len(live) > 1:
            yield f"D {live.pop():016x}"
            if len(live) % 8 == 0:
                yield f"Q {live[0]:016x}"
                yield f"Q {digest():016x}"
        yield "P"
        yield "G"
    if name.startswith("full"):
        # Defer some deletes, then settle as a filter does that cannot grow, and
        # trade old digests for new ones. Growing goes back to deferring.
        for _ in range(2):
            for _ in range(12):
                yield f"D {live.pop(rng.randrange(len(live) // 2)):016x}"
            yield "P"
            yield "S"
            for edit in range(24):
                if edit % 6 == 0:
                    yield "P"
                h = live.pop(rng.randrange(len(live) // 2))
                yield f"D {h:016x}"
                yield f"Q {h:016x}"
                if edit % 2 == 0:
                    live.append(digest())
                    yield f"I {live[-1]:016x}"
            yield "P"
            yield "G"
    yield "P"
    for h in live:
        yield f"Q {h:016x}"
    while live:
        yield f"D {live.pop():016x}"
    yield "P"

def answers(name, text):
    return subprocess.run([model], input=text, capture_output=True, text=True, check=True).stdout

def main():
    write = "--write" in sys.argv
    subprocess.run(["lake", "build", "zeno_model"], cwd=root / "lean", check=True, stdout=subprocess.DEVNULL)
    texts = {n: "\n".join(operations(n)) + "\n" for n in CASES}
    with ThreadPoolExecutor(6) as pool:
        outs = dict(zip(texts, pool.map(lambda n: answers(n, texts[n]), texts)))
    for name in CASES:
        for suffix, text in ((".ops", texts[name]), (".out", outs[name])):
            path = folder / (name + suffix)
            if write:
                path.write_text(text)
            elif path.read_text() != text:
                raise SystemExit(f"{path.relative_to(root)} differs from the model")
        print(f"{name}: {texts[name].count(chr(10))} operations, {outs[name].count(chr(10))} answers")

main()
