"""Applies known mistakes one at a time and demands that the tests notice.

    python3 scripts/mutants.py            all mutants, two at a time
    python3 scripts/mutants.py NAME...    only these
    JOBS=4 python3 scripts/mutants.py

Works on copies in a temporary directory. A mutant counts as caught if a named
test fails, a test process crashes, or one burns CPU_LIMIT seconds of processor
time, which does not depend on how busy the machine is. Exits with an error if
a mutant survives, does not compile, no longer applies, or ends in a way that
proves nothing, such as running out of wall time.
"""
import os, queue, re, shutil, signal, subprocess, sys, tempfile, threading
from pathlib import Path

root = Path(__file__).resolve().parents[1]
# The slowest test binary needs about 3 s on an M4 Pro.
CPU_LIMIT = 120
WALL_LIMIT = 1800
# What a broken filter can do to its process. SIGKILL is not here: that is how
# the system ends processes for its own reasons.
CRASHES = {signal.SIGABRT: "aborts", signal.SIGSEGV: "crashes", signal.SIGBUS: "crashes",
           signal.SIGXCPU: f"never finishes, stopped after {CPU_LIMIT} s of CPU time"}

FORWARD = '''
    if new.q == old.q {
        // Runs move up, lowest first, straight over the ones not yet read.
        let (mut next, mut moved) = (0, Vec::new());
        for r in table.runs().collect::<Vec<_>>() {
            let s = new.slot_of(old.quotient_at(r.slot as u64).unwrap()) as usize;
            let start = s.max(next);
            for k in 0..=r.end - r.start {
                let v = table.dir.raw(r.start + k);
                table.dir.set(start + k, v);
            }
            next = start + r.end - r.start + 1;
            moved.push((s, next));
        }
        for u in 0..table.dir.units() {
            let (mut occupied, mut ends, mut reach) = (0, 0, 0);
            for &(s, next) in &moved {
                occupied |= u64::from(s / UNIT == u) << (s % UNIT);
                ends |= u64::from((next - 1) / UNIT == u) << ((next - 1) % UNIT);
                if s < u * UNIT {
                    reach = next.saturating_sub(u * UNIT);
                }
            }
            table.dir.set_occupied(u, occupied);
            table.dir.set_ends(u, ends);
            table.put_offset(u, reach);
        }
        table.used = plan.used as u64;
        return;
    }
'''

# name: (file, text that occurs once, replacement)
MUTANTS = {
    # Required by docs/04-validation.md.
    "skip-void-child": ("codec.rs", "mark.inside = self.inside;",
                        "mark.inside = if child == 0 { self.inside } else { 0 };"),
    "shortest-fingerprint": ("runs.rs", "it.find(|e| covers(e.code, fresh, w))",
                             "it.by_ref().filter(|e| covers(e.code, fresh, w)).last()"),
    "offset-truncation": ("table.rs", "if stored == SATURATED {", "if false && stored == SATURATED {"),
    "offset-wraps": ("table.rs", "reach.min(usize::from(SATURATED)) as u16", "reach as u16"),
    "one-bit-less": ("codec.rs", "Split::Entry(child, make_code(code, m - 1, to))",
                     "Split::Entry(child, make_code(code, m, to))"),
    "early-width": ("geometry.rs", "            g.e += 1;\n",
                    "            g.e += 1;\n            if g.e + 1 == g.r && self.regime == Regime::Widening {\n"
                    "                g.w = self.w0 + 2 * (u32::from(g.p) + 2).ilog2() as u8;\n            }\n"),
    "skip-slot-zero": ("table.rs", "self.occupied = word(Bitmap::Occupied, self.unit);",
                       "self.occupied = word(Bitmap::Occupied, self.unit) & !u64::from(self.unit == 0);"),
    "forward-move": ("growth.rs", "plan: &Plan) {\n    // Use spare slots", "plan: &Plan) {" + FORWARD + "    // Use spare slots"),
    # Other places where one slip loses a digest or a slot.
    "forget-new-void": ("codec.rs", "mark.ends = self.singles;", "mark.ends = 0;"),
    "swap-outer-child": ("codec.rs", "let outer = usize::from(odd);", "let outer = usize::from(!odd);"),
    "drop-end-directly": ("codec.rs", "            self.drops += 1;\n", "            self.ends -= 1;\n"),
    "inside-before-end": ("codec.rs", "        if self.ends > self.drops {\n            self.drops += 1;\n        } else if self.inside > 0 {\n            self.inside -= 1;\n",
                          "        if self.inside > 0 {\n            self.inside -= 1;\n        } else if self.ends > self.drops {\n            self.drops += 1;\n"),
    "no-clean-up": ("filter.rs", "        if self.deferred > 0 {\n", "        if self.deferred > u64::MAX - 1 {\n"),
    "refuse-unsettled": ("filter.rs", "                self.stop_deferring()?;\n", ""),
    "defer-when-full": ("filter.rs", "        self.settle_at_once = true;\n", ""),
    "wrong-void-end": ("void.rs", "if block & 1 == 0 { mask(d) } else { 0 };", "if block & 1 == 1 { mask(d) } else { 0 };"),
    "keep-spent-section": ("void.rs", "if at > run.end {", "if marks.is_empty() {"),
    "skip-recount": ("void.rs", "marks.inside = marks.inside.min(open);", ""),
    "keep-drops": ("void.rs", "        marks.drops = 0;\n", ""),
    "cut-one-end": ("void.rs", "                cut_ends(table, done.section, hit);\n", ""),
    "keep-empty-run": ("table.rs", "self.dir.set_occupied(u, others);", "let _ = others;"),
    "spread-from-last-end": ("table.rs", "                read = read.max(slot);\n", ""),
    "leave-old-bits": ("table.rs", "                clear(dir, u, 0);\n", "                let _ = clear;\n"),
    "forget-spent-end": ("codec.rs", "if *v == b && k as u64 >= ends {", "if false && *v == b && k as u64 >= ends {"),
    "drop-spare-digits": ("codec.rs", "section[at] = more | v as u32 & (more - 1);", "section[at] = v as u32 & (more - 1);"),
    "settle-by-shifting": ("void.rs", "    recount_inside(table, geo);\n",
                           "    recount_inside(table, geo);\n    if let Some(run) = table.runs().last() {\n"
                           "        let place = Place { start: run.start, end: Some(run.end) };\n"
                           "        let v = table.get(run.end) as u32;\n"
                           "        table.splice(run.slot, place, run.end, 1, &[]).unwrap();\n"
                           "        let place = table.find(run.slot);\n"
                           "        table.splice(run.slot, place, run.end, 0, &[v]).unwrap();\n    }\n"),
    "plan-without-lead": ("growth.rs", "    p.top = next.max(p.used + lead);\n    p.clear_top = p.top.max(p.used + clear);",
                          "    p.top = next.max(p.used);\n    p.clear_top = p.top;\n    let _ = (lead, clear);"),
    "offset-off-by-one": ("table.rs", "let reach = usize::saturating_sub(next, u * UNIT);",
                          "let reach = usize::saturating_sub(next, u * UNIT + 1);"),
    "stale-offset": ("table.rs", "known = Some((next, ends));", "known = Some((next + 1, ends));"),
    "keep-partial-blocks": ("filter.rs", "            self.table.dir.truncate(blocks);\n", ""),
    # Lack of memory must show before any work proportional to the table.
    "read-before-allocating": ("filter.rs", "        let mut scratch = growth::prepare(&mut self.table, &new)?;\n",
                               "        self.plan_growth(&new)?;\n"
                               "        let mut scratch = growth::prepare(&mut self.table, &new)?;\n"),
    "zero-before-widening": ("growth.rs", "    table.dir.reserve_to(layout_slots(new, 0)?",
                             "    table.dir.extend_to(layout_slots(new, 0)?"),
    "no-room-for-tail": ("filter.rs", "        self.table.dir.extend_to(slots / UNIT, new.w)?;\n", "        let _ = slots;\n"),
    # Damaged data must stop a step before anything moves.
    "double-over-damage": ("growth.rs", "    if it.broken {\n        return None;\n    }\n", ""),
    "skip-run-at-gap": ("growth.rs", "let i = old.quotient_at(run.slot as u64).ok_or(Error::Corrupted)?;",
                        "let Some(i) = old.quotient_at(run.slot as u64) else { continue };"),
    "grow-unpaired": ("growth.rs", "for run in table.checked_runs()? {\n        let run = run?;\n", "for run in table.runs() {\n"),
    "clean-over-damage": ("void.rs", " || read_marks(table, run).is_none() {", " {"),
    "clean-run-at-gap": ("void.rs", "if geo.quotient_at(run.slot as u64).is_none() || read_marks", "if read_marks"),
    "clean-unpaired": ("void.rs", "for run in table.checked_runs()? {\n        let run = run?;\n", "for run in table.runs() {\n"),
    "ignore-stray-ends": ("table.rs", "if runs != ends {", "if runs > ends {"),
    "ignore-lost-slots": ("table.rs", "(self.left > 0).then_some(Err(Error::Corrupted))", "None"),
    "ignore-extra-slots": ("table.rs", "self.left.checked_sub(n)", "Some(self.left.saturating_sub(n))"),
    "guess-damaged-marks": ("void.rs", "            .map(|(_, marks)| marks)\n            .ok_or(Error::Corrupted)",
                            "            .map(|(_, marks)| marks)\n            .or(Some(Marks::default()))\n"
                            "            .ok_or(Error::Corrupted)"),
    "remove-from-damage": ("runs.rs", "_ if it.broken => Hit::Broken,", "None if it.broken => Hit::Broken,"),
    "miscount-digits": ("codec.rs", "(64 - v.leading_zeros()).div_ceil(w)", "(64 - v.leading_zeros()) / w + 1"),
}

def copy(to):
    shutil.rmtree(to, ignore_errors=True)
    to.mkdir(parents=True)
    for name in ("src", "tests", "harness"):
        shutil.copytree(root / name, to / name)
    shutil.copytree(root / "lean" / "vectors", to / "lean" / "vectors")
    for name in ("Cargo.toml", "Cargo.lock", "README.md"):
        shutil.copy(root / name, to / name)
    if (root / "benches").exists():
        shutil.copytree(root / "benches", to / "benches")

def cargo(where, target, *args):
    env = dict(os.environ, CARGO_TARGET_DIR=str(target), CARGO_BUILD_JOBS="2", RUST_TEST_THREADS="2")
    cmd = ["cargo", "test", "--offline", "--all-features", "--lib", "--tests", *args]
    if "--no-run" not in args:
        cmd = ["sh", "-c", f'ulimit -t {CPU_LIMIT}; exec "$@"', "sh", *cmd]
    p = subprocess.Popen(cmd, cwd=where, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         start_new_session=True)
    try:
        out, _ = p.communicate(timeout=WALL_LIMIT)
        return p.returncode, out
    except subprocess.TimeoutExpired:
        # Its own process group, so this reaches the test binary as well.
        os.killpg(p.pid, signal.SIGKILL)
        return None, p.communicate()[0]

def verdict(code, out):
    """Whether the tests caught the mutant, and how."""
    failed = sorted(set(re.findall(r"^test (\S+) \.\.\. FAILED", out, re.M)))
    ends = sorted({CRASHES[int(s)] for s in re.findall(r"\(signal: (\d+)", out) if int(s) in CRASHES})
    if failed or ends:
        return True, "; ".join([f"{len(failed)} tests fail: " + ", ".join(failed)] * bool(failed) + ends)
    if code == 0:
        return False, "SURVIVED"
    why = f"no result after {WALL_LIMIT} s" if code is None else f"exit {code} without a failed test"
    return False, f"INCONCLUSIVE, {why}\n" + out[-1500:]

def check(name, where, target):
    copy(where)
    if name != "unchanged":
        file, old, new = MUTANTS[name]
        path = where / "src" / file
        text = path.read_text()
        if text.count(old) != 1:
            return False, f"applies {text.count(old)} times"
        path.write_text(text.replace(old, new))
    code, out = cargo(where, target, "--no-run")
    if code:
        return False, "does not compile\n" + out[-1500:]
    code, out = cargo(where, target, "--no-fail-fast")
    if name == "unchanged":
        return code == 0, "passes" if code == 0 else out[-3000:]
    return verdict(code, out)

def main():
    names = sys.argv[1:] or ["unchanged", *MUTANTS]
    todo, results = queue.Queue(), {}
    for name in names:
        todo.put(name)
    with tempfile.TemporaryDirectory() as tmp:
        def work(k):
            while True:
                try:
                    name = todo.get_nowait()
                except queue.Empty:
                    return
                results[name] = check(name, Path(tmp) / f"crate{k}", Path(tmp) / f"target{k}")
                print(f"{'ok  ' if results[name][0] else 'FAIL'} {name}: {results[name][1]}", flush=True)
        workers = [threading.Thread(target=work, args=(k,)) for k in range(int(os.environ.get("JOBS", 2)))]
        for t in workers:
            t.start()
        for t in workers:
            t.join()
    if len(results) != len(names) or not all(ok for ok, _ in results.values()):
        raise SystemExit("a mutant survived or gave no result")
    print(f"{len(names)} runs as expected")

if __name__ == "__main__":
    main()
