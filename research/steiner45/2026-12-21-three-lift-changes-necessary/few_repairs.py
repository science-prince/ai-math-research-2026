"""Exact attempted repair by changing at most two ordinary X orbits."""
from runpy import run_path
from pathlib import Path
from itertools import combinations
from hashlib import sha256
import contextlib, io, sys
with contextlib.redirect_stdout(io.StringIO()):
 K=run_path(str(Path(__file__).parent/'verify.py'))
globals().update({n:K[n] for n in ['M','X','Y','V','B','B5','G','R5','core','yst','lift','orbit','mask','points','anchors','cycles','Xm','covered','Sx','Sy','NF']})
rr=M['triple'][0]; yrep=[m for f,m in rr if f>=4]; xrep=[(f,m) for f,m in rr if f<4]
N=core|yst|lift(yrep)
assert len(N)==818
Xrep=sorted({min(o) for v in combinations(sorted(X),5) if len(o:=orbit(mask(v)))==9})
cases={}
Ls=Path('cycle-trades.log').read_text().splitlines()
for l in Ls:
 if l.startswith('pass 2'):
  q=l.split(); b=int(q[2])
  assert b.bit_count()==2
  cases[b]=[int(x) for x in q[3:]]
assert 'budget 0 compatible 165 distinct repair masks 0 nodes 45' in Ls
assert 'budget 1 compatible 1393 distinct repair masks 0 nodes 813' in Ls
assert 'budget 2 compatible 4992 distinct repair masks 11 nodes 9223' in Ls
assert len(cases)==11
rows=[]
for b in sorted(cases):
 i,j=(i for i in range(18) if b>>i&1)
 f,g=xrep[i][0],xrep[j][0]
 if f!=g:
  print(b,'different anchors; unique restoration repeats both removed four-sets')
  continue
 L=N|lift(m for t,(_,m) in enumerate(xrep) if t not in (i,j))
 a=anchors[f]; u=(xrep[i][1]|xrep[j][1])^a
 z=tuple(points(u));assert len(z)==8
 hits=[]
 for run in combinations(z[1:],3):
  qa=mask((z[0],)+run);qb=u^qa
  pa,pb=a|qa,a|qb
  if {pa,pb}=={xrep[i][1],xrep[j][1]}:continue
  oa,ob=orbit(pa),orbit(pb)
  assert len(oa)==len(ob)==27
  if any((pa&v).bit_count()>=6 for v in oa if v!=pa):continue
  if any((pb&v).bit_count()>=6 for v in ob if v!=pb):continue
  if any((pa&v).bit_count()>=6 for v in ob):continue
  if any((pa&w).bit_count()>=6 or (pb&w).bit_count()>=6 for w in L):continue
  hits.append((pa,pb))
 print(b,'same anchor',f,'alternative admissible ordinary partitions',len(hits),hits)
 for a,b in hits:
  full=[m for t,(_,m) in enumerate(xrep) if t not in (i,j)]+[a,b]
  rows.append(full)
print('total distinct alternative oriented sets',len(rows))
if '--emit' in sys.argv:
 print('BEGIN')
 print(len(N));print(*sorted(N));print(*Xrep)
 for g in G:print(*g)
 for row in rows: print("s",*row)
