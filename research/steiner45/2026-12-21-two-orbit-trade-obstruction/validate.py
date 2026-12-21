from collections import Counter
from hashlib import sha256
from itertools import combinations,product
from pathlib import Path
import sys
def take(a):return [i for i in range(45) if (a>>i)&1]
def mask(P):return sum(1<<i for i in P)
def gperm(a,b,c):
    return tuple(9*((x+a)%3)+3*((y+b)%3)+(z+c+a*y)%3 for x,y,z in product(range(3),repeat=3))+tuple(
       27+3*((x+b)%3)+(y+c+a*x)%3 for x,y in product(range(3),repeat=2))+tuple(
       36+3*((x+a)%3)+(y+c-(a+x)*b)%3 for x,y in product(range(3),repeat=2))
def extend(a):
    pts=take(a);return tuple(mask(g[i] for i in pts) for g in G)
def literal_blocks(P):return set(q for b in P for q in extend(b))
d=Path(__file__).resolve().parent
d0=(d/'input.txt').read_text().splitlines()
C = list(map(int,d0[1].split()))
A = list(map(int,d0[2].split()))
G = [tuple(map(int,s.split())) for s in d0[3:30]]
assert int(d0[0])==len(C) and len(G)==27 and len(A)==8
assert G==[gperm(*abc) for abc in product(range(3),repeat=3)]
assert all(set(g)==set(range(45)) for g in G)
assert {tuple(g[h[i]] for i in range(45)) for g in G for h in G}==set(G)
X=mask(range(27,36)); V=(1<<45)-1; W=V^X
assert {min(extend(mask(P))) for P in combinations(range(27,36),5) if len(set(extend(mask(P))))==27}==set(A[:4])
assert {min(extend(mask(P))) for P in combinations(range(36,45),5) if len(set(extend(mask(P))))==27}==set(A[4:])
alls=[tuple(map(int,s.split())) for s in d0[31:]]
assert len(alls)==int(d0[30])==181 and len(set(alls))==181
B=literal_blocks(C)
assert len(B)==413 and all(z.bit_count()==9 for z in B)
cache={}
for s in alls:
    assert len(s)==18 and tuple(sorted(s))==s
    assert Counter(b&X for b in s)=={A[1]:9,A[2]:9}
    for a in (A[1],A[2]):
        E=[b&W for b in s if b&X==a]
        assert all(e.bit_count()==4 for e in E) and sum(E)==W and (sum(e.bit_count() for e in E)==W.bit_count())
        assert all(not(e&u) for e,u in combinations(E,2))
    for b in s:
        if b not in cache:
            orb=extend(b)
            assert len(set(orb))==27 and all((b&z).bit_count()<6 for z in orb if z!=b)
            assert all((b&z).bit_count()<6 for z in B)
            cache[b]=orb
    assert all((b&q).bit_count()<6 for b,c in combinations(s,2) for q in cache[c])
print('181 literal pairs; 18 full orbits per pair; two exterior 36-partitions; compatible pinned 413-core; distinct representative masks across pairs:',len(cache))
if len(sys.argv)==4:
  core,nocore,trade=map(Path,sys.argv[1:])
  def summary(L):
      z=[tuple(map(int,s.split()[1:])) for s in L.read_text().splitlines() if s.startswith('s ')]
      assert len(z)==362 and {(n,f) for n,f,*_ in z}=={(n,f) for n in range(181)for f in (0,3)}
      assert all(not (win or cap) for _,_,_,_,_,win,cap in z)
      return [(f,sum(r[2] for r in z if r[1]==f), sum(r[3]==36 for r in z if r[1]==f), sum(r[4]for r in z if r[1]==f))for f in (0,3)]
  assert summary(core)==[(0,7167,54,124),(3,1847,0,0)]
  assert summary(nocore)==[(0,11465,127,454),(3,2443,0,0)]
  # Text t rows carry paired columns; parse complete values directly.
  t=[s.split() for s in trade.read_text().splitlines() if s.startswith('t ')]
  assert len(t)==181 and [int(r[1]) for r in t]==list(range(181))
  assert sum(int(r[3])for r in t)==44 and sum(int(r[3])>0 for r in t)==37
  assert sum(int(r[5]) for r in t)==31 and sum(int(r[6]) for r in t)==0
  assert sum(int(r[8])for r in t)==104 and sum(int(r[9]) for r in t)==0
  assert all(int(r[11])==int(r[12])==int(r[14])==0 for r in t)
  print('full-core and no-core exact tests: 362 each; capped zero; completed third none')
  print('legal two-orbit trades: 44 in 37 pair sources; 88 third-family tests; 31/0 full initial point-domains; exact 104 DFS nodes; success zero; capped zero')
  for p in (core,nocore,trade):print(p.name,sha256(p.read_bytes()).hexdigest())
