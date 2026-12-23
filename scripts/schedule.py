"""Produce exact slot counts. Python integers, no floating-point addressing."""
import sys
print("q,r,epoch,slots")
for q in range(6,41):
    for r in (1,2,3,4,8):
        for e in range(r):
            goal=1<<(q*r+e)
            lo,hi=1<<q,2<<q
            while hi-lo>1:
                m=(lo+hi)//2
                if m**r<=goal: lo=m
                else: hi=m
            if not lo**r<=goal<(lo+1)**r: sys.exit("bad root")
            print(f"{q},{r},{e},{lo}")
