"""Exact slot counts floor(2^(q + e/r)). Python integers, no floating point.

    python3 scripts/schedule.py > harness/schedule.csv
"""
Q = range(6, 41)
R = (1, 2, 3, 4, 8)

def root(q, r, e):
    goal, lo, hi = 1 << (q * r + e), 1 << q, 2 << q
    while hi - lo > 1:
        m = (lo + hi) // 2
        if m**r <= goal: lo = m
        else: hi = m
    if not lo**r <= goal < (lo + 1)**r:
        raise SystemExit("bad root")
    return lo

if __name__ == "__main__":
    print("q,r,epoch,slots")
    for q in Q:
        for r in R:
            for e in range(r):
                print(f"{q},{r},{e},{root(q, r, e)}")
