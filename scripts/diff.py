"""Independent prefix model for a frozen cohort, q=8, width=4."""
import sys
prefixes=set()
hashes={}
hits=0
lines=0
for line in open(sys.argv[1]):
    t,i,h,y=line.strip().split(",")
    t,i,h,y=int(t),int(i),int(h,16),int(y)
    if (t,i)!=divmod(lines,4096) or y not in (0,1):
        raise SystemExit(f"malformed at {lines}")
    if t==0:
        hashes[i]=h
        if i<48:
            prefixes.add(h>>53)
    if hashes[i]!=h or y!=int(h>>53 in prefixes):
        raise SystemExit(f"prefix mismatch epoch={t} key={i}")
    hits+=y
    lines+=1
if lines!=11*4096:
    raise SystemExit("short output")
print(f"reference prefix comparison: {lines} queries, {hits} positives",file=sys.stderr)
if list(hashes.values()) != [int(s,16) for s in open("harness/upstream-hashes.txt")]:
    raise SystemExit("upstream input drift")
