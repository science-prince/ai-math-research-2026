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


# This counterpart uses (s,t)=(2,1), a regular right-shift (0,2,0),
# and zero central shifts on the two exchanged shores.
U=(tuple(act(2*b,a+2,2*(a*b-c)+4*b) for a,b,c in T)
   +tuple(36+3*((2*a)%3)+(-2*b)%3 for a,b in product(range(3),repeat=2))
   +tuple(27+3*a+(-2*b)%3 for a,b in product(range(3),repeat=2)))
assert sorted(U)==list(range(45))
assert {tuple(g[U[i]] for i in range(45)) for g in G}=={
        tuple(U[g[i]] for i in range(45)) for g in G}
assert {U[i] for i in w["X"]}==w["Y"]
def move(b,g):
    return mask(g[i] for i in pts(b))

source=[12222223360,12281970712,12482781328,12486557696,12500074754,12582912513,
80937746433,287091755264,561988509696,562238062692,1249432963072,2211237593632,
2486385512448,4410260455556,8808575534088,8945779408896,18703911485506,22071442669568]
assert Counter(anchors.index(b&w["Xm"]) for b in source)=={1:9,2:9}
assert len(covered(core|lift(source)))==899*84
YR=[6253472384037,6253476581568,6390911926281,6390921822288,6390946072576,6390995239936,6253606739984,6254026295296,6255628255242,6399501533698,6409169149952,6254546141952,6427418558752,6287900344320,6391448244228,6262333374464,6274980806656,6395608957056]
for a,b in zip(source,YR):
    check=orbit(move(a,U))
    assert b in check and (b&w["Ym"])==min(q&w["Ym"] for q in check)
S5=[2130874220545,2130442191368,4054461972481,4055120216196,4054717648896]
Z=core|XO|lift(YR)|w['R5']|lift(S5)
assert len(Z)==1655
C=covered(Z)
assert [len(C&H)for H in (NF,Sx,Sy)]==[1347,540,540] and [len(C&OR[a])for a in anchors]==[0,972,972,0,0,972,972,0]
assert sha256(''.join(f'{b}\n'for b in sorted(Z)).encode()).hexdigest()=="54c67cc4c0ec69d786b39893132cbf2877bdd99b5e0f95bca535defd4902a482"

from itertools import combinations
from collections import defaultdict
V=w["V"]; tracks=[]
for f in (0,3,4,7):
   a=anchors[f]
   S=w['X'] if f<4 else w['Y'];W=V-S
   MW=mask(W);rel=[(b&MW,6-(b&a).bit_count()) for b in Z if (b&a).bit_count()>=2]
   A=[];own=defaultdict(list)
   for et in combinations(sorted(W),4):
       e=mask(et)
       if any((m&e).bit_count()>=v for m,v in rel):continue
       b=a|e;O=orbit(b)
       if len(O)!=27 or any((b&q).bit_count()>=6 for q in O if b!=q):continue
       own_e=len(A);A.append((b,e,O,f))
       for j in et:own[j].append(own_e)
   K=[{j for j,(q,e2,O2,_) in enumerate(A) if j!=i and not e&e2 and all((b&c).bit_count()<6 for c in O2)}
      for i,(b,e,O,_) in enumerate(A)]
   n=0
   def search(L,U):
      global n
      n+=1
      if not U:return []
      cs=min((L&set(own[j]) for j in pts(U)),key=len)
      for k in sorted(cs):
         z=search(L&K[k],U^A[k][1])
         if z is not None:return [k]+z
      return None
   z=search(set(range(len(A))),MW)
   print('missing family',f,'candidates',len(A),'uncovered points',[j for j in sorted(W) if not own[j]],'visited',n,'found',z is not None,flush=True)
   tracks+=A

LA=[mask(p)for p in combinations(sorted(w['X']),4)]
LB=[mask(p)for p in combinations(sorted(w['Y']),4)]
extra4=[]
for x in LA:
    rel=[(b,6-(b&(x|1)).bit_count()) for b in Z if (b&(x|1)).bit_count()>=2]
    for y in LB:
        if any((b&y).bit_count()>=v for b,v in rel):continue
        b=x|y|1; O=orbit(b)
        assert len(O)==27
        if any((b&c).bit_count()>=6 for c in O if b!=c):continue
        extra4.append((b,0,O,8))
print("compatible (1R,4X,4Y)",len(extra4),flush=True)
T=tracks+extra4

N=len(T); Q=[sum(1<<j for j,(d,h,P,g) in enumerate(T) if j>i and all((b&v).bit_count()<6 for v in P)) for i,(b,e,O,f) in enumerate(T)]
best=[];n=0
def clique(L,O):
    global best,n
    n+=1
    if len(O)>len(best):best=O
    while L.bit_count()+len(O)>len(best):
       a=L&-L;L^=a;i=a.bit_length()-1
       clique(L&Q[i],O+[i])
clique((1<<N)-1,[])
R=Z|lift(T[i][0]for i in best);cov=covered(R)
print('global extras',N,len(best),n,[(T[i][3],T[i][0])for i in best],'literal',len(R),len(cov),[len(cov&OR[a])for a in anchors],sha256(''.join(f'{b}\n'for b in sorted(R)).encode()).hexdigest(),flush=True)

assert [sum(f==i for b,e,O,f in tracks) for i in (0,3,4,7)]==[3,3,2,3]
assert [sum(f==i for b,e,O,f in T) for i in (0,3,4,7,8)]==[3,3,2,3,2]
assert len(best)==7 and n==45
assert [T[i][0] for i in best]==[10603282564,8806764380168,6609686233184,5428973174785,5437428613160,6463925785104,6980127162369]
assert len(R)==1844 and len(cov)==154896
assert [len(cov&H) for H in (NF,Sx,Sy)]==[1347,540,540]
assert [len(cov&OR[i]) for i in anchors]==[216,972,972,108,216,972,972,108]
assert sha256(''.join(f'{b}\n' for b in sorted(R)).encode()).hexdigest()=="5bff5a4ff476d299e6419dab8a6cbc27665acbf140b07deab0928be2cddb1380"
