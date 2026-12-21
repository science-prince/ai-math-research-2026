#!/usr/bin/env python3
"""Literal audit of four full ordinary families from one transformed pair."""
import contextlib
import io
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import runpy
import sys

p = Path(sys.argv[1] if len(sys.argv)>1 else "../2026-12-21-three-families-restore-five/verify.py")
with contextlib.redirect_stdout(io.StringIO()):
    w = runpy.run_path(str(p))
G,T,mask,pts,act = (w[k] for k in ("G","triples","mask","points","coords"))
core,NF,Sx,Sy,OR,anchors = (w[k] for k in ("core","NF","Sx","Sy","OR","anchors"))
orbit,lift,covered = (w[k] for k in ("orbit","lift","covered"))
X = [(f,b) for f,b in w["rr"] if f<4]
XO = lift(b for f,b in X)
assert len(XO)==486

# Regular chart: phi(a,b,c)=(b,2a,2(ab-c)); right-shift by (0,2,0).
# Shore charts follow the involutive exchange of the two axis stabilizers.
U = (tuple(act(b,2*a+2,2*(a*b-c)+2*b) for a,b,c in T)
     + tuple(36+3*a+(2-2*b)%3 for a,b in product(range(3),repeat=2))
     + tuple(27+3*((2*a)%3)+(-2*b)%3 for a,b in product(range(3),repeat=2)))
assert sorted(U)==list(range(45))
assert {tuple(g[U[i]] for i in range(45)) for g in G}=={
        tuple(U[g[i]] for i in range(45)) for g in G}
assert {U[i] for i in w["X"]}==w["Y"]
def move(b,g):
    return mask(g[i] for i in pts(b))
Y=[]
for f,b in X:
    same_anchor=min(move(move(b,U),g)&w["Ym"] for g in G)
    rep=next(move(move(b,U),g) for g in G if move(move(b,U),g)&w["Ym"]==same_anchor)
    Y.append((anchors.index(same_anchor),rep))
assert Counter(f for f,b in Y)=={5:9,6:9}
YO=lift(b for f,b in Y)
assert len(YO)==486 and not XO&YO
D={b for b in core if any((b&c).bit_count()>=6 for c in YO)}
assert D==orbit(5016524965908) and len(D)==9
B=(core-D)|XO|YO
print("normalizer",*U)
print("Y reps",Y)
print("released",len(D),"canonical",min(D))
for O in (w["R5"],w["yst"]):
    B|={b for b in O if all((b&c).bit_count()<6 for c in B)}
assert lift(B)==B
C=covered(B)
assert len(B)==1511 and len(C)==126924
assert [len(C&OR[a]) for a in anchors]==[0,972,972,0,0,972,972,0]
assert [len(C&H) for H in (NF,Sx,Sy)]==[1320,540,0]
D=NF-C
assert len(D)==27
assert sorted({min(orbit(b)) for b in D})==[3164180,5016522852356,5016523915280]
digest=sha256("".join(f"{b}\n" for b in sorted(B)).encode()).hexdigest()
assert digest=="bd2254886bdcb684b29552cb2040b51d086c265d8c82b3d919be4af36c02f8c8"
print("blocks",len(B),"sixes",len(C),"NF/X-stabilized/Y-stabilized",[len(C&H) for H in (NF,Sx,Sy)])
print("ordinary",[len(C&OR[a]) for a in anchors])
print("lost nonfree representatives",[3164180,5016522852356,5016523915280])
print("developed SHA256",digest)
