"""Verify the fixed R37 bases, replay exhaustive old-family tests, and audit literals.
Usage: python3 verify_extension.py PATH_TO_R37_BUNDLE ./search_stars
The R37 directory's verify_lifts.py and verify.py are parsed as literals only.
"""
import ast
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import subprocess
import sys
from witnesses import CASES, ALTERNATE
R37=Path(sys.argv[1]).resolve()
SOLVER=Path(sys.argv[2]).resolve()
def load(file,digest):
 data=(R37/file).read_bytes()
 assert sha256(data).hexdigest()==digest,(file,"hash")
 return {t.targets[0].id: t.value for t in ast.parse(data).body if isinstance(t,ast.Assign) and len(t.targets)==1 and isinstance(t.targets[0],ast.Name)}
R=load("verify_lifts.py","8e023a4c7ded1844a6a5f2274120d4c553f3bd73b64bc49b911b24d7c1224b89")
P0=load("verify.py","6488e7e2876092eed195aa525065b2a62a3a3d720cdd11712425111c5641d23c")
W,D=ast.literal_eval(R["A"]),ast.literal_eval(R["D"])
ids,rows,pool=(ast.literal_eval(P0[k]) for k in ("IDs","rows","pool"))
P=list(product(range(3),repeat=3))
I={g:i for i,g in enumerate(P)}
X=tuple(range(27,36)); Y=tuple(range(36,45))
def mul(g,h):return ((g[0]+h[0])%3,(g[1]+h[1])%3,(g[2]+h[2]+g[0]*h[1])%3)
def action(g):
 a,b,c=g
 return tuple(I[mul(g,h)] for h in P)+tuple(27+3*((u+b)%3)+(v+c+a*u)%3 for u,v in product(range(3),repeat=2))+tuple(36+3*((u+a)%3)+(v+c-(a+u)*b)%3 for u,v in product(range(3),repeat=2))
perm=list(map(action,P))
assert all(tuple(p[q[i]] for i in range(45))==action(mul(g,h)) for g,p in zip(P,perm) for h,q in zip(P,perm))
def mask(xs):return sum(1<<x for x in xs)
def pts(a):return tuple(i for i in range(45) if a>>i&1)
def orbit(b):return {mask(p[i] for i in pts(b)) for p in perm}
def dev(bs):return set().union(*(orbit(b) for b in bs))
def center(dx,dy):
 groups={(0,u,v):mask(I[u,v,w] for w in range(3)) for u,v in product(range(3),repeat=2)}
 groups.update({(s,u):mask(18+9*s+3*u+v for v in range(3)) for s in (1,2) for u in range(3)})
 triples=[[(s,u) for u in range(3)] for s in (1,2)]
 for u,v in product(range(3),repeat=2):
  triples.append([(1,v),(2,u),(0,u,v)])
  for j,(a,b) in enumerate((dx,dy),1):
   w,z=(u+a)%3,(v+b)%3
   t=-(v+z)%3 if j==1 else -(u+w)%3
   triples.append([(j,t),(0,u,v),(0,w,z)])
 for a,b in set(D)-{dx,dy}:
  triples.extend({tuple(sorted((0,(u+t*a)%3,(v+t*b)%3) for t in range(3))) for u,v in product(range(3),repeat=2)})
 B={sum(groups[k] for k in t) for t in triples}
 assert len(B)==35 and dev(B)==B
 return B
def cycles(p):
 alive=set(range(45))
 while alive:
  start=min(alive)
  cyc=[]; v=start
  while v in alive:
   cyc.append(v); alive.remove(v);v=p[v]
  assert v==start
  yield tuple(cyc)
NFREE=set()
for p in perm[1:]:
 cyc=list(cycles(p));f=[c[0] for c in cyc if len(c)==1]
 assert len(f) in (0,3) and {len(c) for c in cyc}<={1,3}
 triples=[mask(c) for c in cyc if len(c)==3]+([mask(f)] if f else [])
 NFREE.update(a|b for a,b in combinations(triples,2))
STAB={a|(1<<v) for side in (X,Y) for A in combinations(side,5) if len(orbit(a:=mask(A)))==9 for v in range(45) if v not in side}
assert len(NFREE)==1347 and len(STAB)==1296 and not NFREE&STAB
AOLD=[mask([27,28,29,30,33]),mask([36,37,38,39,42])]
def stars(a):
 side=X if pts(a)[0]<36 else Y
 assert a.bit_count()==5 and all(q in side for q in pts(a)) and len(orbit(a))==27
 S={b|(1<<x) for b in orbit(a) for x in range(45) if x not in side}
 assert len(S)==972
 return S
def sixes(B):
 result=set()
 for b in B:
  assert b.bit_count()==9
  S={mask(U) for U in combinations(pts(b),6)}
  assert len(S)==84 and not S&result,(b,next(iter(S&result),None))
  result.update(S)
 return result
def lift(base, reps, anchors):
 new=dev(reps)
 assert len(reps)==9*len(anchors)
 assert len(new)==27*len(reps) and not new&base and dev(new)==new
 L=sixes(base|new)
 Z=set().union(*(stars(a) for a in anchors))
 assert len(Z)==972*len(anchors) and not (Z&sixes(base)) and (NFREE|STAB|Z)<=L
 return len(L)
for (i,j),C in zip(ids,rows):
 label=f"{i}{j}"
 six,stable=W[i,j]
 M=center(D[i],D[j])|dev([pool[k] for k in C])
 assert len(M)==413 and len(dev(six))==162 and len(dev(stable))==324
 assert all((len(set(pts(b))&set(X)),len(set(pts(b))&set(Y)))==(4,4) for b in dev(six))
 base=M|dev(six+stable);assert len(base)==899 and dev(base)==base
 S=sixes(base);assert len(S)==75516 and NFREE|STAB<=S and not S&set().union(*(stars(a) for a in AOLD))
 raw="\n".join([str(len(base))," ".join(map(str,sorted(base)))," ".join(map(str,AOLD))]+[" ".join(map(str,p)) for p in perm])+"\n"
 r=subprocess.run([SOLVER],input=raw,text=True,capture_output=True,check=True)
 found={}
 for line in r.stdout.splitlines():
  if line.startswith("mode "):
   _,mode,status,_,nodes=line.split();mode=int(mode);found[mode]=[status,int(nodes),[]]
  elif line[0].isdigit():
   found[mode][2].append(tuple(map(int,line.split())))
  else:
   print(label,line,flush=True)
 assert found==CASES[label],(label,found,CASES[label])
 assert found[0][0]=="NO"
 notes=[]
 for mode in (1,2):
  status,nodes,wr=found[mode]
  if status=="YES":
   assert all(s==mode-1 for s,_ in wr)
   assert lift(base,[b for _,b in wr],[AOLD[mode-1]])==95928
  notes.append((status,nodes))
 print(label,"old family joint",found[0][:2],"separate",notes,flush=True)
 if label in ALTERNATE:
  a,b,WIT=ALTERNATE[label]
  assert (a,b)!=tuple(AOLD)
  assert lift(base,WIT,[a,b])==116340
  print(label,"literal 1385 with 1944 changed ordinary obligations",a,b,flush=True)
