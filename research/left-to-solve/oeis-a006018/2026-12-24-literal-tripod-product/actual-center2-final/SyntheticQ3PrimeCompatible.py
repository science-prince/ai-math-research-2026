
"""Second q=3 toy: adding the early-branch small-prime period gate does not fix it."""
from pathlib import Path
from math import lcm
import runpy
M=runpy.run_path(str(Path(__file__).with_name("ProofFence-prior.py")))
F=(5,5,-6,6,6,-5,-5,6,6,-6,-6,5,5,-6,-6,5,-5,-5,6,6,-5,6,6,6,-6,-6,6,-6,-6,-6)
P=len(F)
H=7
S=8
X={0,13,15,28}
Y={(x+H)%P for x in X}
assert not X&Y and 60%P==0
six=tuple(H if x in X else -H if x in Y else F[x] for x in range(P))
T=lambda x:x+H+F[(x+H)%P]
assert [T(x) for x in sorted(X)]==[13,15,28,30]
assert all(x+F[x]+F[(x+F[x])%P]==x for x in range(P))
K=[{-H,H,F[x]}-{six[x]} for x in range(P)]
U=[sum(1<<d for d in range(1,H+1) if d not in q) for q in K]
def cross(w):
    return sum(y+w[y%len(w)]>=0 for y in range(-max(w),0))
seven=next(w for w in M["auto"](tuple(U),S) if max(w)==S and cross(w)%2==0)
assert cross(F)%2 and cross(six)%2==0
for w,opts in [(six,[{-H,H,F[x]} for x in range(P)]),
               (seven,[s|{-S,S} for s in K])]:
    for x in range(lcm(P,len(w))):
        d=w[x%len(w)]
        assert w[(x+d)%len(w)]==-d and d in opts[x%P]
        assert all(z+w[(x+z)%len(w)]<0 for z in opts[x%P] if z<d)
print("prime-compatible synthetic: F period",P,"sixth selected one strand, seventh escape period",len(seven),"cuts",cross(F),cross(six),cross(seven))
