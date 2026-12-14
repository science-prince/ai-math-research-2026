from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations
assert __debug__
def arc(q):
 # atan(1/q), 20 terms (last negative), next positive
 v=sum(Q((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(20))
 return v,v+Q(1,41*q**41)
a,b=arc(5);c,d=arc(239)
P=Q(31415926535,10**10);R=Q(31415926536,10**10)
assert P<16*a-4*d<16*b-4*c<R
assert (10**6-1)*R<10**6*P
assert (2*10**6-1)*Q(3141592654,10**9)<2*10**6*P
q,u=5000,25073
assert Q(21,5)<Q(u-(4*q*q)//u,q)<Q(422,100)
assert Q(u,q)**2-4>Q(422,100)**2
assert u**2 * (4*400**2-61**2) > 4*25000**2*400**2
D=10**13
t=[tuple(map(int,v.split())) for v in Path("upper.txt").read_text().splitlines()]
assert len(t)==14
import re
leansrc=Path("Upper.lean").read_text().split("def points")[0]
assert t==[(int(x),int(y)) for x,y in re.findall(r"\((-?\d+),(-?\d+)\)",leansrc)]
pts=t+[(-x,-y) for x,y in t]
dist=min((x-z)**2+(y-w)**2-4*D**2 for (x,y),(z,w) in combinations(pts,2))
room=min(50149380974000**2-x*x-y*y for x,y in pts)
assert dist>0 and room>0
print("PASS Machin bounds, cosine domain, radial thresholds, midpoint constant")
print("PASS 28 centers, 378 pairs, minimum squared separation slack",dist,"minimum squared containment slack",room)
