"""Runs the benchmark experiments and stores every raw number.

    python3 scripts/bench.py smoke            a few seconds, checks the plumbing
    python3 scripts/bench.py memory fpr       independent of machine load, runs in parallel
    python3 scripts/bench.py timing           one process at a time, wants a quiet machine
    python3 scripts/bench.py narrow           timing with 4 to 16 slot bits, about a minute
    python3 scripts/bench.py large            timing with 2^24 keys, several minutes
    python3 scripts/bench.py all

Each case ends up in results/<source id>/<case>/ with manifest.json, raw.csv,
growth.csv, summary.md and reproduce.sh. Every measurement is its own process;
timed cases visit the competitors in a different order in every trial. The
driver itself is documented in benches/growth/main.rs.

Ends with an error if a run of this crate failed, lost a key or did not check.
Failures of the published C++ filter are only listed.
"""
import csv, hashlib, json, math, os, platform, random, re, shutil, statistics, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

root = Path(__file__).resolve().parents[1]
SEEDS = (7, 42, 2026)
TRIALS = 7
CXXFLAGS = "-std=c++20 -O3 -mcpu=native -pthread".split()
if platform.machine() not in ("arm64", "aarch64"):
    CXXFLAGS = "-std=c++20 -O3 -march=native -pthread".split()

def compiled_files(artifact):
    """What rustc read to make a file, from the dependency list next to it."""
    path = Path(artifact)
    name = path.stem.removeprefix("lib") if path.suffix == ".rlib" else path.name
    listed = re.findall(r"^([^#\s].*):$", path.with_name(name + ".d").read_text(), re.M)
    return {(root / p.replace("\\ ", " ")).resolve() for p in listed}

def source_id(files):
    h = hashlib.sha256()
    for p in sorted(files):
        h.update(p.relative_to(root).as_posix().encode() + b"\0" + p.read_bytes())
    git = subprocess.run(["git", "rev-parse", "--short=12", "HEAD"], cwd=root, capture_output=True, text=True)
    prefix = git.stdout.strip() + "-" if git.returncode == 0 else ""
    return f"{prefix}src-{h.hexdigest()[:12]}"

def build(tmp):
    """Builds both drivers into tmp and returns every source file behind them."""
    # Compiler errors go to stderr, which stays visible.
    done = subprocess.run(["cargo", "build", "--quiet", "--offline", "--locked", "--release", "--features", "internals", "--bench", "growth",
                           "--message-format=json-render-diagnostics"], cwd=root, stdout=subprocess.PIPE, text=True)
    if done.returncode:
        raise SystemExit("benchmark driver not built")
    made = {m["target"]["name"]: m for m in map(json.loads, done.stdout.splitlines()) if m.get("reason") == "compiler-artifact"}
    driver = made["growth"]["executable"]
    library = next(f for f in made["zeno_filter"]["filenames"] if f.endswith(".rlib"))
    # Work on copies, so that rebuilding does not disturb a running experiment.
    shutil.copy(driver, tmp / "growth")
    if platform.machine() in ("arm64", "aarch64"):
        (tmp / "immintrin.h").touch()
    done = subprocess.run([os.environ.get("CXX", "c++"), *CXXFLAGS, f"-I{tmp}", "-Ireference/upstream/include",
                           "benches/official.cpp", "-o", str(tmp / "official")], cwd=root, capture_output=True, text=True)
    if done.returncode:
        print("official C++ filter not built, its rows will be missing:\n" + done.stderr[-600:])
    return compiled_files(driver) | compiled_files(library) | {root / "Cargo.toml", root / "Cargo.lock", root / "benches/official.cpp"}

def job(pass_, trial=0, seed=42, **args):
    return dict(pass_=pass_, trial=trial, seed=seed, args=args)

def execute(tmp, j):
    a = dict(j["args"], seed=j["seed"])
    official = a.get("impl") == "official"
    exe = tmp / ("official" if official else "growth")
    base = dict(pass_=j["pass_"], trial=j["trial"], **a)
    if not exe.exists():
        return [], []
    cmd = [str(exe), j["pass_"], *(f"{k}={v}" for k, v in a.items())]
    load, t = os.getloadavg()[0], time.time()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=300)
        status, text = p.returncode, p.stdout
    except subprocess.TimeoutExpired as e:
        status, text = "timeout", (e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
    base.update(load=round(load, 1), seconds=round(time.time() - t, 2), status=status)
    rows = {"run": [], "growth": []}
    for line in text.splitlines():
        kind, *fields = line.split(" ")
        if kind in rows:
            rows[kind].append({**base, **dict(f.split("=", 1) for f in fields)})
    if status != 0 and not rows["run"]:
        # Failures stay in the tables.
        rows["run"].append(base)
    return rows["run"], rows["growth"]

def median(rows, key):
    v = [float(r[key]) for r in rows if r.get(key) not in (None, "", "NaN")]
    return statistics.median(v) if v else math.nan

def spread(rows, key):
    v = sorted(float(r[key]) for r in rows if r.get(key) not in (None, "", "NaN"))
    if not v:
        return "NA"
    if len(v) < 4:
        return f"{statistics.median(v):.1f}"
    lo, _, hi = statistics.quantiles(v, n=4)
    return f"{statistics.median(v):.1f} [{lo:.1f}, {hi:.1f}]"

def ratio(rows, base, key):
    """Median of per-trial ratios with a bootstrap 95% interval."""
    by = {r["trial"]: float(r[key]) for r in base if r.get(key) not in (None, "", "NaN")}
    v = [float(r[key]) / by[r["trial"]] for r in rows if r["trial"] in by and r.get(key) not in (None, "", "NaN")]
    if len(v) < 3:
        return "NA"
    rng = random.Random(1)
    boot = sorted(statistics.median(rng.choices(v, k=len(v))) for _ in range(2000))
    return f"{statistics.median(v):.2f} [{boot[50]:.2f}, {boot[1949]:.2f}]"

def label(r):
    parts = [r.get("impl", "zeno")]
    for key, mark in (("r", "r="), ("w0", "w="), ("regime", ""), ("alpha", "α="), ("order", ""), ("design", "")):
        if key in r and not (key == "r" and parts[0] in ("static", "bloom")):
            parts.append(mark + str(r[key]))
    return " ".join(parts)

def table(head, rows):
    return "\n".join(["| " + " | ".join(head) + " |", "|" + "---|" * len(head),
                      *("| " + " | ".join(map(str, r)) + " |" for r in rows)]) + "\n"

def groups(rows, *keys):
    out = {}
    for r in rows:
        out.setdefault(tuple(r.get(k, "") for k in keys), []).append(r)
    return out

def missed(row):
    return sum(int(x) for x in str(row.get("fn") or 0).split("/"))

def failures(runs, growths):
    """Records of runs that crashed, denied a present key or never looked."""
    unchecked = lambda r: "fn" not in r and r["pass_"] != "directory"
    return [r for r in runs if r["status"] != 0 or missed(r) or unchecked(r)] + [g for g in growths if missed(g)]

def failure_list(bad):
    return "" if not bad else "\nFailed runs:\n\n" + "".join(
        f"- {label(r)} n={r.get('n')} seed={r['seed']}: exit {r['status']}, false negatives {r.get('fn', 'not counted')}\n" for r in bad)

def throughput_summary(runs, _):
    out = ""
    for (kind, n), rows in groups(runs, "workload", "n").items():
        by = groups(rows, "impl", "r")
        base = by.get(("zeno", 4), [])
        hashed = " Includes hashing the keys with MurmurHash64A." if any(r.get("hash") == 1 for r in rows) else ""
        out += f"\n### {kind}, n = {n}\n\nThread CPU time per operation in ns, median [IQR].{hashed}\n\n" + table(
            ["", "all operations", "without growth", "vs zeno r=4", "hit", "miss", "remove", "slowest growth, ms", "bytes/key"],
            [[label(v[0]), spread(v, "total_cpu"), spread(v, "steady_cpu"), ratio(v, base, "total_cpu"), spread(v, "pos_cpu"),
              spread(v, "neg_cpu"), spread(v, "del_cpu"), f"{median(v, 'worst_grow_cpu') / 1e6:.2f}",
              f"{median(v, 'bytes') / max(1, median(v, 'len')):.2f}"] for v in by.values()])
    return out

def latency_summary(runs, _):
    return "\nWall time of one insert including the growth it triggers, in ns, median over trials.\n\n" + table(
        ["", "n", "p50", "p95", "p99", "p99.9", "worst", "growths"],
        [[label(v[0]), v[0]["n"], *(f"{median(v, k):.0f}" for k in ("p50", "p95", "p99", "p999", "worst", "growths"))]
         for v in groups(runs, "impl", "r", "n").values()])

def steps_summary(_, growths):
    out = []
    shown = lambda x, digits: "–" if math.isnan(x) else f"{x:.{digits}f}"
    for v in groups(growths, "impl", "r", "w0", "regime", "alpha").values():
        late = [g for g in v if int(g["slots"]) >= 1 << 14] or v
        size = lambda g: max(int(g["heap_before"]), int(g["heap_live"]))
        first, last = v[0], v[-1]
        ends = {k: float(late[-1].get(k) or "nan") for k in ("pos_before", "neg_before", "pos_after", "neg_after")}
        moved = sum(int(g.get("relocations") or 0) for g in v) / max(1, int(last["inserted"])) if "relocations" in last else math.nan
        out.append([label(first), len(v), f"{max(int(g['peak_extra']) / size(g) for g in late):.1%}",
                    f"{max(8 * int(g['heap_peak']) / int(g['len']) for g in late):.1f}",
                    f"{statistics.mean(int(g['slots']) / int(g['len']) for g in late):.3f}", shown(moved, 2),
                    *(shown(ends[k], 0) for k in ends)])
    return ("\nOnly steps that end with at least 2^14 slots enter the maxima. Query columns are CPU ns around the last step.\n\n"
            + table(["", "growths", "extra peak during growth", "peak bits/key", "mean N/len after growth", "moved slots/insert",
                     "hit before", "miss before", "hit after", "miss after"], out))

def narrow_summary(_, growths):
    late = [g for g in growths if int(g["slots_before"]) >= 1 << 14 and g["insert_cpu"] != "NaN"]
    by = groups(late, "r", "w0", "regime", "slots_before")
    return ("\nRight before a growth step, when the table is fullest. CPU ns, median over seeds; inserts since the step before.\n\n"
            + table(["", "slots", "keys", "longest cluster", "insert", "hit", "miss"],
                    [[label(v[0]), k[-1], *(f"{median(v, c):.0f}" for c in ("inserted", "cluster_before", "insert_cpu", "pos_before", "neg_before"))]
                     for k, v in by.items()]))

def fpr_summary(runs, _):
    last = {}
    for r in runs:
        last[label(r), r["seed"]] = r
    return "\nFalse-positive rate at the end of each run with its Wilson 95% interval.\n\n" + table(
        ["", "seed", "periods", "slot bits", "bits/key", "false positives", "queries", "rate", "interval"],
        [[label(r), r["seed"], r.get("period", ""), r.get("w", ""), f"{float(r.get('bits_per_key') or 8 * int(r['bytes']) / int(r['len'])):.2f}",
          r["fp"], r["negatives"], f"{float(r['fpr']):.3g}",
          f"{float(r['fpr_low']):.3g} – {float(r['fpr_high']):.3g}" if "fpr_low" in r else ""] for r in last.values()])

def voids_summary(runs, _):
    return "\nWall ns; three quarters of the old keys removed after eight doublings, then one more doubling.\n\n" + table(
        ["", "n", "p50", "p99", "slowest remove", "next growth ms", "marker slots before", "after removes", "after growth", "rate before growth", "after"],
        [[label(v[0]), v[0]["n"], *(f"{median(v, k):.0f}" for k in ("del_p50", "del_p99", "del_worst")), f"{median(v, 'grow_ns') / 1e6:.2f}",
          *(f"{median(v, k):.0f}" for k in ("markers_before", "markers_after", "markers_settled")),
          f"{median(v, 'fpr_before_settling'):.4f}", f"{median(v, 'fpr_settled'):.4f}"]
         for v in groups(runs, "impl", "order", "w0", "n").values()])

def directory_summary(runs, _):
    return "\nOne dependent random access per step, CPU ns, median.\n\n" + table(
        ["log2 slots", "design", "blocks", "directory bytes", "unused bytes", "ns"],
        [[k[0], k[1], v[0]["blocks"], v[0]["dir_bytes"], v[0]["waste"], spread(v, "cpu")]
         for k, v in groups(runs, "log_slots", "design").items()])

def pairs(items):
    """Every competitor in every trial, rotated so that nobody always goes first."""
    jobs = []
    for t in range(TRIALS):
        first = t % len(items)
        for pass_, args in items[first:] + items[:first]:
            jobs.append(job(pass_, trial=t, seed=SEEDS[t % 3], **args))
    return jobs

def competitors(n, workload, rs=(1, 2, 4, 8)):
    who = [dict(impl="zeno", r=r) for r in rs] + [dict(impl="copy", r=1), dict(impl="static", r=1)]
    if workload != "churn":
        who.append(dict(impl="bloom", r=1, target=0.0003))
    if workload == "uniform":
        # The published filter hashes its keys itself, so everyone else has to
        # pay for the same hash function here.
        who = [dict(w, hash=1) for w in who] + [dict(impl="official", r=r) for r in rs]
    return [("throughput", dict(w, n=n, workload=workload)) for w in who]

def cases(suite):
    k16, m1, m4 = 1 << 16, 1 << 20, 1 << 22
    if suite == "smoke":
        yield "smoke-throughput", pairs([("throughput", dict(impl=i, r=r, n=4096, workload="uniform")) for i, r in
                                         (("zeno", 4), ("copy", 1), ("official", 4))]), throughput_summary, False
        yield "smoke-steps", [job("steps", impl="zeno", r=2, n=20000, probes=100)], steps_summary, True
        yield "smoke-fpr", [job("fpr", impl="zeno", r=2, w0=6, n=20000, negatives=20000)], fpr_summary, True
    if suite in ("memory", "all"):
        yield "e2-memory", [job("steps", impl=i, r=r, w0=16, n=m1) for r in (1, 2, 4, 8) for i in ("zeno", "copy", "official")] + [
            job("steps", impl=i, r=r, w0=8, regime="widening", n=m1) for r in (1, 4) for i in ("zeno", "copy")] + [
            job("steps", impl="bloom", r=1, n=m1, target=0.0003)], steps_summary, True
    if suite in ("fpr", "all"):
        yield "e3-rates", [job("fpr", seed=s, impl="zeno", r=2, w0=w, regime=g, n=m1, negatives=NEGATIVES[w, g])
                           for w in (4, 8, 12, 16) for g in ("fixed", "widening") for s in SEEDS], fpr_summary, True
        yield "e7-rates", [job("fpr", seed=s, n=m1, negatives=1 << 22, **who) for s in SEEDS for who in (
            *(dict(impl="zeno", r=r, w0=16) for r in (1, 2, 4, 8)), dict(impl="static", r=1, w0=16), dict(impl="static", r=1, w0=13),
            dict(impl="bloom", r=1, target=0.0003), *(dict(impl="official", r=r, w0=16) for r in (1, 2, 4)))], fpr_summary, True
    if suite in ("timing", "all"):
        yield "e1-steps", [job("steps", impl="zeno", r=r, alpha=900, n=m1, probes=100000) for r in (1, 2, 3, 4, 8)] + [
            job("steps", impl="zeno", r=4, alpha=a, n=m1, probes=100000) for a in (750, 850, 950)], steps_summary, False
        yield "e4-directory", pairs([("directory", dict(log_slots=s, design=d)) for s in (16, 18, 20, 22, 24, 26)
                                     for d in ("geometric", "page", "unit")]), directory_summary, False
        yield "e5-voids", pairs([("voids", dict(impl=i, r=1, q0=11, w0=w, n=n, order=o)) for w, n in ((4, 1024), (8, 1024))
                                 for o in ("reverse", "random", "churn") for i in ("zeno", "eager")]), voids_summary, False
        yield "e7-throughput", pairs([c for n in (k16, m1) for w in ("uniform", "mixed", "churn", "repeat")
                                      for c in competitors(n, w)]), throughput_summary, False
        yield "e7-latency", pairs([("latency", dict(impl=i, r=r, n=m4)) for i, r in
                                   (("zeno", 1), ("zeno", 2), ("zeno", 4), ("zeno", 8), ("copy", 1))]), latency_summary, False
        yield "skew", pairs([("throughput", dict(impl="zeno", r=4, n=n, workload="skew")) for n in (4096, 16384, 65536)]), throughput_summary, False
    if suite in ("narrow", "all"):
        yield "narrow", [job("steps", seed=s, impl="zeno", r=r, w0=w, regime=g, n=n, probes=20000) for s in SEEDS for r, w, g, n in (
            (1, 4, "fixed", m1), (4, 4, "fixed", m1), (1, 4, "widening", m1), (1, 8, "fixed", 2 * m4), (4, 8, "fixed", m4),
            (1, 8, "widening", m4), (1, 12, "fixed", m4), (1, 16, "fixed", 2 * m4))], narrow_summary, False
    if suite in ("large", "all"):
        yield "e7-large", pairs([("throughput", dict(impl=i, r=r, q0=12, n=1 << 24, workload="uniform")) for i, r in
                                 (("zeno", 1), ("zeno", 2), ("zeno", 4), ("zeno", 8), ("copy", 1), ("static", 1))]), throughput_summary, False

# Sample sizes fixed after a pilot run with 2^20 queries, aiming at 200 false
# positives per rate and capped at 2^26.
NEGATIVES = {(4, "fixed"): 1 << 20, (4, "widening"): 1 << 20, (8, "fixed"): 1 << 20, (8, "widening"): 1 << 20,
             (12, "fixed"): 1 << 20, (12, "widening"): 1 << 22, (16, "fixed"): 1 << 22, (16, "widening"): 1 << 24}

def write_csv(path, rows):
    keys = list(dict.fromkeys(k for r in rows for k in r))
    with path.open("w", newline="") as f:
        w = csv.DictWriter(f, keys, restval="NA")
        w.writeheader()
        w.writerows(rows)

def command(*cmd):
    try:
        return subprocess.run(cmd, capture_output=True, text=True, cwd=root).stdout.strip()
    except OSError:
        return ""

def main():
    suites, broken = sys.argv[1:] or ["smoke"], 0
    plan = [(suite, list(cases(suite))) for suite in suites]
    unknown = [suite for suite, found in plan if not found]
    if unknown:
        raise SystemExit("unknown suite " + ", ".join(unknown))
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        ident = source_id(build(tmp))
        for suite, found in plan:
            for name, jobs, summary, parallel in found:
                began, load = time.time(), os.getloadavg()
                with ThreadPoolExecutor(4 if parallel else 1) as pool:
                    done = list(pool.map(lambda j: execute(tmp, j), jobs))
                runs, growths = [r for a, _ in done for r in a], [g for _, b in done for g in b]
                bad = failures(runs, growths)
                # Failed runs stay in the raw data and in the list of failures.
                whole = [[r for r in rows if r["status"] == 0] for rows in (runs, growths)]
                broken += sum(r.get("impl") != "official" for r in bad)
                out = root / "results" / ident / name
                out.mkdir(parents=True, exist_ok=True)
                write_csv(out / "raw.csv", runs)
                write_csv(out / "growth.csv", growths)
                manifest = dict(
                    case=name, source=ident, date=time.strftime("%Y-%m-%d %H:%M:%S %z"), seconds=round(time.time() - began, 1),
                    parallel=parallel, load_before=load, load_after=os.getloadavg(), cores=os.cpu_count(),
                    machine=platform.machine(), system=platform.platform(),
                    cpu=command("sysctl", "-n", "machdep.cpu.brand_string") or platform.processor(),
                    memory_bytes=command("sysctl", "-n", "hw.memsize"), rustc=command("rustc", "-Vv"), cargo_profile="bench (release, debug=1)",
                    rustflags=os.environ.get("RUSTFLAGS", ""), cxx=command(os.environ.get("CXX", "c++"), "--version").split("\n")[0],
                    cxxflags=CXXFLAGS, allocator="system", upstream="ce1042265236cdaa39763f5af01a52d03f9c38d7, arm64 uses its scalar fallback",
                    jobs=[dict(pass_=j["pass_"], trial=j["trial"], seed=j["seed"], **j["args"]) for j in jobs])
                (out / "manifest.json").write_text(json.dumps(manifest, indent=1, ensure_ascii=False) + "\n")
                (out / "summary.md").write_text(f"# {name}\n\nLoad average {load[0]:.0f} on {os.cpu_count()} cores at the start.\n"
                                                + summary(*whole) + failure_list(bad))
                (out / "reproduce.sh").write_text(f"#!/bin/sh\n# Sources must hash to {ident}.\nset -eu\ncd \"$(dirname \"$0\")/../../..\"\n"
                                                  f"python3 scripts/bench.py {suite}\n")
                (out / "reproduce.sh").chmod(0o755)
                print(f"{name}: {len(jobs)} runs in {time.time() - began:.0f} s, load {load[0]:.0f}, {len(bad)} failed", flush=True)
    if broken:
        raise SystemExit(f"{broken} records of this crate failed, see the summaries")

if __name__ == "__main__":
    main()
