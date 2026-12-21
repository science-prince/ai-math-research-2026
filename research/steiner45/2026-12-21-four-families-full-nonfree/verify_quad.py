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
source=[12213953537,12214356480,12230918176,12482904336,12549360704,149933785120,287095947272,356079648769,562239180800,699475689488,1111995981826,2211245461568,2211522314244,4478982946816,8808306835590,13206655336456,17604668555904,18703945040128]
Y=[]
for b in source:
    ob=orbit(move(b,U))
    same=min(s&w["Ym"] for s in ob)
    rep=min(s for s in ob if s&w["Ym"]==same)
    Y.append((anchors.index(same),rep))
assert Counter(f for f,b in Y)=={5:9,6:9}
YO=lift(b for f,b in Y)
assert len(YO)==486 and not XO&YO
Q=core|XO|YO
assert len(Q)==1385
B=Q|w["R5"]; C=covered(B)
v=[len(C&OR[a]) for a in anchors]
assert [len(C&H) for H in (NF,Sx,Sy)]==[1347,540,0]
assert v==[0,972,972,0,0,972,972,0] and len(B)==1520 and len(C)==127680
digest=sha256("".join(f"{b}\n" for b in sorted(B)).encode()).hexdigest()
assert digest=="03c56f765c1b8ade890bacd59eb6be38ba8191f60358dbdacf96e19c293a1ffc"
print("1520 checkpoint",len(B),len(C),v,digest)

from itertools import combinations
S=set(w["Y"]); W=set(range(45))-S
H=sorted({min(o) for v in combinations(sorted(S),5) if len(o:=orbit(mask(v)))==9})
Q=[]
for f,a in enumerate(H):
    st=[g for g in G if move(a,g)==a]
    assert len(st)==3
    jt=st[1]
    cyc={i:min(i,jt[i],jt[jt[i]]) for i in W}
    assert len(set(cyc.values()))==12 and all(jt[i]!=i for i in W)
    rel=[(b&mask(W),6-(b&a).bit_count()) for b in B if (b&a).bit_count()>=2]
    good=[]
    for e in combinations(sorted(W),4):
        if len({cyc[i] for i in e})<4:continue
        m=mask(e)
        if any((m&z).bit_count()>=v for z,v in rel):continue
        b=a|m
        if b!=min(move(b,g) for g in st):continue
        o=orbit(b)
        if len(o)!=27 or any((b&b2).bit_count()>=6 for b2 in o if b2!=b):continue
        good.append((b,o,f))
    Q+=good; print('candidates',a,len(good),'cycle counts',sorted(Counter(cyc[i] for b,o,f in good for i in pts(b&a^b)).items()))
best=[]; nodes=0
def dfs(L,old):
    global best,nodes
    nodes+=1
    if len(old)>len(best):best=old
    for k,c in enumerate(L):
        if len(L)-k+len(old)<=len(best):break
        b,o,f=c
        dfs([w for w in L[k+1:] if all((b&v).bit_count()<6 for v in w[1])],old+[c])
dfs(Q,[])
new=B|lift(b for b,o,f in best)
D=covered(new)
print('max Y restore',len(best),'nodes',nodes,'literal',len(new),len(D),'NF,Xst,Yst',[len(D&K) for K in (NF,Sx,Sy)],'reps',[b for b,o,f in best])
print('ordinary final',[len(D&OR[a]) for a in anchors])
print('sha final',sha256("".join(f"{b}\n"for b in sorted(new)).encode()).hexdigest())

assert len(best)==4 and nodes==1269
assert len(new)==1628 and len(D)==136752
assert set(b for b,o,f in best)=={2130840650882,2130438521360,4054717726848,4054452805632}
assert [len(D&K) for K in (NF,Sx,Sy)]==[1347,540,432]
assert [len(D&OR[a]) for a in anchors]==[0,972,972,0,0,972,972,0]
assert sha256("".join(f"{b}\n"for b in sorted(new)).encode()).hexdigest()=="c44601e34b2d444e6877a77a0a380f9eaeb0585510c4c70e8f262a49796d9284"
