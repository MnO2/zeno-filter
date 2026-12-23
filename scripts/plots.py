"""Draws docs/plots/*.svg from one results directory.

    python3 scripts/plots.py results/<source id>
"""
import csv, math, statistics, sys
from collections import defaultdict
from pathlib import Path

root = Path(__file__).resolve().parents[1]
INK, SOFT, GRID, SURFACE = "#191919", "#666666", "#e6e6e6", "#ffffff"
BLUE, ORANGE, AQUA = "#257de0", "#f47230", "#00b894"
W, H, LEFT, RIGHT, TOP, BOTTOM = 720, 440, 64, 28, 104, 56

def rows(folder, case, name="raw.csv"):
    path = folder / case / name
    return list(csv.DictReader(path.open())) if path.exists() else []

def number(r, k):
    return float(r[k])

class Plot:
    def __init__(self, title, subtitle, x, y, xname, yname):
        self.x, self.y = x, y
        self.out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" role="img" '
                    f'aria-label="{title}" font-family="system-ui, -apple-system, Segoe UI, sans-serif" font-size="12">',
                    f'<rect width="{W}" height="{H}" fill="{SURFACE}"/>',
                    self.text(LEFT, 26, title, INK, size=16, weight=600), self.text(LEFT, 45, subtitle, SOFT)]
        for v, label in y["ticks"]:
            p = self.py(v)
            self.out += [f'<line x1="{LEFT}" x2="{W - RIGHT}" y1="{p:.1f}" y2="{p:.1f}" stroke="{GRID}"/>',
                         self.text(LEFT - 8, p + 4, label, SOFT, "end")]
        for v, label in x["ticks"]:
            self.out.append(self.text(self.px(v), H - BOTTOM + 20, label, SOFT, "middle"))
        self.out += [self.text(W - RIGHT, H - 12, xname, SOFT, "end"), self.text(LEFT, TOP - 10, yname, SOFT)]

    @staticmethod
    def text(x, y, s, fill, anchor="start", size=12, weight=400):
        s = s.replace("&", "&amp;").replace("<", "&lt;")
        return f'<text x="{x:.1f}" y="{y:.1f}" fill="{fill}" text-anchor="{anchor}" font-size="{size}" font-weight="{weight}">{s}</text>'

    def scale(self, axis, v, a, b):
        f = math.log if axis.get("log") else float
        return a + (f(v) - f(axis["lo"])) / (f(axis["hi"]) - f(axis["lo"])) * (b - a)

    def px(self, v):
        return self.scale(self.x, v, LEFT, W - RIGHT)

    def py(self, v):
        return self.scale(self.y, v, H - BOTTOM, TOP)

    def legend(self, entries):
        x = LEFT
        for color, name in entries:
            self.out += [f'<circle cx="{x + 5}" cy="62" r="5" fill="{color}"/>', self.text(x + 15, 66, name, INK)]
            x += 30 + 6.6 * len(name)

    def line(self, points, color):
        d = " ".join(f"{self.px(x):.1f},{self.py(y):.1f}" for x, y in points)
        self.out.append(f'<polyline points="{d}" fill="none" stroke="{color}" stroke-width="2" stroke-linejoin="round" stroke-linecap="round"/>')

    def dot(self, x, y, color, label="", dx=9, dy=4, anchor="start"):
        px, py = self.px(x), self.py(y)
        self.out.append(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="5" fill="{color}" stroke="{SURFACE}" stroke-width="2"/>')
        if label:
            self.out.append(self.text(px + dx, py + dy, label, INK, anchor))

    def save(self, name):
        path = root / "docs" / "plots" / name
        path.parent.mkdir(exist_ok=True)
        path.write_text("\n".join(self.out + ["</svg>"]) + "\n")
        print(path.relative_to(root))

def ticks(values, form="{:g}".format):
    return [(v, form(v)) for v in values]

def growth_memory(folder):
    g = [r for r in rows(folder, "e2-memory", "growth.csv") if r["r"] == "4" and r["w0"] == "16"]
    if not g:
        return
    p = Plot("Memory needed while growing", "Peak bits per key during each growth step, 16-bit slots, 4 steps per doubling",
             dict(lo=2 ** 13, hi=2 ** 20, log=True, ticks=[(2 ** k, f"2^{k}") for k in range(13, 21)]),
             dict(lo=0, hi=60, ticks=ticks(range(0, 61, 10))), "keys in the filter", "bits per key")
    series = [("copy", ORANGE, "build a new table"), ("official", AQUA, "published C++, in place"), ("zeno", BLUE, "this crate, in place")]
    p.legend([(c, n) for _, c, n in reversed(series)])
    for impl, color, _ in series:
        pts = [(number(r, "len"), 8 * number(r, "heap_peak") / number(r, "len")) for r in g if r["impl"] == impl and number(r, "len") >= 2 ** 13]
        p.line(pts, color)
        p.dot(*pts[-1], color)
    p.save("growth-memory.svg")

def rate_memory(folder):
    e3, e7 = rows(folder, "e3-rates"), rows(folder, "e7-rates")
    if not e3 or not e7:
        return
    p = Plot("False positives against memory", "After inserting 2^20 keys, starting from 2^8 slots; three seeds, median",
             dict(lo=10, hi=75, ticks=ticks(range(10, 71, 10))),
             dict(lo=1e-5, hi=1, log=True, ticks=[(10.0 ** -k, t) for k, t in enumerate(("100%", "10%", "1%", "0.1%", "0.01%", "0.001%"))]),
             "bits per key", "false-positive rate")
    p.legend([(BLUE, "fixed slots"), (ORANGE, "widening slots"), (AQUA, "other filters")])
    last = {}
    for r in e3:
        last[r["regime"], int(r["w0"]), r["seed"]] = r
    for regime, color in (("fixed", BLUE), ("widening", ORANGE)):
        pts = []
        for w in (4, 8, 12, 16):
            mine = [r for k, r in last.items() if k[:2] == (regime, w)]
            pts.append((statistics.median(number(r, "bits_per_key") for r in mine), statistics.median(number(r, "fpr") for r in mine), w))
        for x, y, w in pts:
            left = regime == "fixed"
            p.dot(x, y, color, f"{w} bits", dx=-9 if left else 9, anchor="end" if left else "start")
    other = defaultdict(dict)
    for r in e7:
        if r["impl"] in ("static", "bloom"):
            other[r["impl"], r["w0"]][r["seed"]] = r
    names = {"static": "size known in advance, {} bits", "bloom": "scalable Bloom"}
    for (impl, w), by in other.items():
        x = statistics.median(8 * number(r, "bytes") / number(r, "len") for r in by.values())
        right = impl == "bloom"
        p.dot(x, statistics.median(number(r, "fpr") for r in by.values()), AQUA, names[impl].format(w),
              dx=-9 if right else 9, anchor="end" if right else "start")
    p.save("rate-memory.svg")

def peak_pause(folder):
    late, g = rows(folder, "e7-large"), rows(folder, "e2-memory", "growth.csv")
    if not late or not g:
        return
    peak = {}
    for r in g:
        if r["w0"] == "16" and number(r, "slots") >= 2 ** 14:
            k = r["impl"], r["r"]
            peak[k] = max(peak.get(k, 0), 8 * number(r, "heap_peak") / number(r, "len"))
    pause = defaultdict(list)
    for r in late:
        if r["status"] == "0" and r["impl"] in ("zeno", "copy"):
            pause[r["impl"], r["r"]].append(number(r, "worst_grow_cpu") / 1e6)
    top = 100 * math.ceil(1.15 * max(statistics.median(v) for v in pause.values()) / 100)
    p = Plot("Peak memory against the longest pause", "By growth steps per doubling. Longest step up to 2^24 keys, CPU time; peak memory up to 2^20 keys",
             dict(lo=0, hi=top, ticks=ticks(range(0, top + 1, 200))), dict(lo=0, hi=80, ticks=ticks(range(0, 81, 20))),
             "longest growth step, ms", "peak bits per key")
    p.legend([(BLUE, "in place"), (ORANGE, "build a new table")])
    for (impl, r), v in sorted(pause.items()):
        p.dot(statistics.median(v), peak[impl, r], BLUE if impl == "zeno" else ORANGE,
              f"{r} step{'s' if r != '1' else ''}", dx=-9 if r == "4" else 9, anchor="end" if r == "4" else "start")
    p.save("peak-pause.svg")

def directory(folder):
    data = rows(folder, "e4-directory")
    if not data:
        return
    p = Plot("Directory size", "Bytes of block pointers for 16-bit slots; both axes logarithmic",
             dict(lo=2 ** 15.6, hi=2 ** 26.4, log=True, ticks=[(2 ** k, f"2^{k}") for k in range(16, 27, 2)]),
             dict(lo=1e2, hi=1e8, log=True, ticks=[(1e2, "100 B"), (1e3, "1 kB"), (1e4, "10 kB"), (1e5, "100 kB"), (1e6, "1 MB"), (1e7, "10 MB"), (1e8, "100 MB")]),
             "slots", "directory size")
    series = [("unit", ORANGE, "one block per 64 slots"), ("page", AQUA, "4 KiB pages"), ("geometric", BLUE, "geometric blocks (this crate)")]
    p.legend([(c, n) for _, c, n in reversed(series)])
    for design, color, _ in series:
        pts = sorted({(2 ** int(r["log_slots"]), number(r, "dir_bytes")) for r in data if r["design"] == design})
        p.line(pts, color)
        for x, y in pts:
            p.dot(x, y, color)
    p.save("directory.svg")

folder = Path(sys.argv[1])
for draw in (growth_memory, rate_memory, peak_pause, directory):
    draw(folder)
