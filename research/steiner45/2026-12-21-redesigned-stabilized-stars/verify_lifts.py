"""Exact lift audit using the literal, hashed R30 bases (never executes prior source).

Usage: python3 verify_lifts.py /path/to/heisenberg-free-stars
Default base directory: baseline/ beside this file (contains the three R30 files).
"""
import ast,sys
from pathlib import Path
from itertools import combinations,product
from hashlib import sha256
from collections import Counter

BASE=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent/"baseline"
HASHES={
 "verify.py":"6488e7e2876092eed195aa525065b2a62a3a3d720cdd11712425111c5641d23c",
 "verify_stars.py":"49bf523b65cab087129d6604a533db300ada699b9a000622b1f0909199955c1b",
 "verify_free_stars.py":"70f6ee7694e8da941ee5feccf8e557143c23ccc9c0d18262cb803f94e1a60cf4"}
tables={}
for f,checksum in HASHES.items():
 data=(BASE/f).read_bytes()
 assert sha256(data).hexdigest()==checksum,(f,"baseline hash mismatch")
 tables[f]=ast.parse(data)
def arr(file,name):
 return ast.literal_eval(next(t.value for t in tables[file].body
  if isinstance(t,ast.Assign) and any(isinstance(x,ast.Name) and x.id==name for x in t.targets)))
IDs=arr("verify.py","IDs")
rows=arr("verify.py","rows")
pool=arr("verify.py","pool")
adds=arr("verify_stars.py","add")
mores=arr("verify_free_stars.py","reps")
D=((1,0),(0,1),(1,1),(1,2))
assert IDs==[[i,j] for i,j in product(range(4),repeat=2) if i!=0 and j!=1 and i!=j]

P=list(product(range(3),repeat=3))
e,z=(0,0,0),(0,0,1)
def mul(g,h):
 a,b,c=g; x,y,w=h
 return ((a+x)%3,(b+y)%3,(c+w+a*y)%3)
def perm(g):
 a,b,c=g
 return (tuple(P.index(mul(g,k)) for k in P)
  +tuple(27+3*((u+b)%3)+(v+c+a*u)%3 for u,v in product(range(3),repeat=2))
  +tuple(36+3*((u+a)%3)+(v+c-(a+u)*b)%3 for u,v in product(range(3),repeat=2)))
perms=[perm(g) for g in P]
for g,p in zip(P,perms):
 for h,q in zip(P,perms):
  assert tuple(p[i] for i in q)==perm(mul(g,h))
ptsx=range(27,36);ptsy=range(36,45)
def mask(q):return sum(1<<j for j in q)
def pts(a):
 while a:
  f=a&-a; a-=f; yield f.bit_length()-1
def dev(a,p):return mask(p[i] for i in pts(a))
def orb(a):return tuple(sorted({dev(a,p) for p in perms}))
def cycles(p):
 q=set(range(45));o=[]
 while q:
  i=min(q);c=[]
  while i in q:
   q.remove(i); c.append(i); i=p[i]
  o.append(tuple(c))
 return o
def full_union(reps):
 return {b for a in reps for b in orb(a)}
def skeleton(dx,dy):
 H={}
 for C0 in cycles(perm(z)):
  assert len(C0)==3
  i=min(C0)
  k=(0,*P[i][:2]) if i<27 else (1,(i-27)//3) if i<36 else (2,(i-36)//3)
  H[k]=mask(C0)
 triples=[[(1,b) for b in range(3)],[(2,a) for a in range(3)]]
 for a,b in product(range(3),repeat=2):
  triples.append([(1,b),(2,a),(0,a,b)])
  for j,(u,v) in enumerate((dx,dy),1):
   c,d=(a+u)%3,(b+v)%3
   w=-(b+d)%3 if j==1 else -(a+c)%3
   triples.append([(j,w),(0,a,b),(0,c,d)])
 for u,v in D:
  if (u,v) in (dx,dy):continue
  triples+=sorted({tuple(sorted((0,(a+t*u)%3,(b+t*v)%3) for t in range(3)))
                   for a,b in product(range(3),repeat=2)})
 ans={sum(H[k] for k in T) for T in triples}
 assert len(ans)==35 and full_union(ans)==ans
 return ans

def target_sets():
 nfree=set()
 for p in perms[1:]:
  o=cycles(p)
  assert all(len(c) in (1,3) for c in o)
  F=[c[0] for c in o if len(c)==1]
  assert len(F) in (0,3)
  m=[mask(c) for c in o if len(c)==3]+([mask(F)] if F else [])
  nfree.update(a|b for a,b in combinations(m,2))
 stars=[]
 for side in (ptsx,ptsy):
  for c in combinations(side,5):
   A=mask(c)
   if len(orb(A))<27:
    stars.extend(A|(1<<w) for w in range(45) if w not in side)
 star=set(stars)
 assert len(nfree)==1347 and len(star)==len(stars)==1296 and not (nfree&star)
 return nfree,star
NFREE,STAR=target_sets()
def generate():
 data=[]
 for u,v in [(4,4),(4,5),(5,4)]:
  xs=[mask(q) for q in combinations(ptsx,u)]
  ys=[mask(q) for q in combinations(ptsy,v)]
  seen=set();out=[]
  for x in xs:
   for y in ys:
    s=x|y
    if s in seen:continue
    o=orb(s);seen.update(o)
    assert len(o)==27
    if all((o[0]&z).bit_count()<=5 for z in o[1:]):out.append(o)
  data.extend(sorted(out))
  print((u,v),"safe",len(out),flush=True)
 return data
T=generate()
assert len(T)==357
adj=[0]*len(T)
for j,o in enumerate(T):
 for i in range(j):
  if all((T[i][0]&z).bit_count()<=5 for z in o):
   adj[i]|=1<<j;adj[j]|=1<<i
C=[[] for _ in range(8)]
def rec(v,stack):
 C[len(stack)].append(stack)
 if len(stack)==7:return
 while v:
  f=v&-v; v-=f
  i=f.bit_length()-1
  rec(v&adj[i],stack+(i,))
rec((1<<len(T))-1,())
assert list(map(len,C))==[1,357,14754,94818,77874,5508,36,0]
def orbit_domains(B):
 # Pair representatives contain regular root e or have no R point if already nine long.
 return [[a|1 for a in o if all(((a|1)&b).bit_count()<=5 for b in B)] if o[0].bit_count()==8 else
   [o[0]] if all((o[0]&b).bit_count()<=5 for b in B) else [] for o in T]
def find_witness(cl,domains):
 if any(not domains[i] for i in cl):return None
 def rec2(d,out):
  if not d:return out
  i=min(d,key=lambda k:len(d[k])); li=d[i]; d2={j:d[j] for j in d if j!=i}
  for a in li:
   ds={j:[b for b in v if (a&b).bit_count()<=5] for j,v in d2.items()}
   if all(ds.values()):
    w=rec2(ds,out+[a])
    if w is not None:return w
  return None
 return rec2({i:domains[i] for i in cl},[])
def literal_check(B,rep):
 new={t for r in rep for t in orb(r)}
 assert len(new)==27*len(rep) and not(new&B)
 assert all((x&y).bit_count()<=5 for x,y in combinations(new,2))
 assert all((x&y).bit_count()<=5 for x in new for y in B)
 inc=set()
 for b in B|new:
  six={mask(t) for t in combinations(pts(b),6)}
  assert len(six)==84 and not(six&inc)
  inc.update(six)
 return inc

A={
(1,0):(
 [1088774209537,10137599213569,6144084934657,5894305742849,16529986945025,6190792704001],
 [2134615525380,2130874236930,2130438266881,4058748290049,4054786770944,4054583349506,145359962113,17600142639112,76706480130,72880291888,141599735938,4402207264773]),
(1,2):([1088774209537,6833427185665,5894305742849,10353287102465,23658156261377,11730629427201],[2138894765056,2131377520833,2132526760448,4055027941377,4055791305730,4054451356164,9350009585697,279139319816,4181722114,8804011884610,76638355468,282813534209]),
(1,3):([1088774209537,6833427185665,5880212881409,10328859475969,14887967260673,6944693682177],[2138895876100,2147492053504,2130438258753,4063039082497,4058844758018,4054717826052,72905392144,4402207293450,141600030721,1107497582626,282796777473,4405998911748]),
(2,0):([5313545633793,7032203640833,1628866347009,10328859475969,10566424854529,2993994858497],[2141045393408,2147484696585,2130312299522,4054990210048,4056730829314,4054474293253,1107497582856,17600104890438,557678870529,1103673425937,17665066336288,4194439172]),
(2,3):([5313545633793,10353287102465,2709050621953,10566424854529,2993994858497,14595506831361],[2130590041088,2131377530881,2130442190978,4088812011524,4063039074306,4056597266433,8804011900934,2206979850248,557676757249,1103672385800,17596355183618,2203267891201]),
(3,0):([5206708322305,5933631537153,1628866347009,14887967260673,11246506082305,6944693682177],[2138994376706,2130437998084,2130849042433,4071630049282,4058744233985,4055525490692,9353784459272,2206975660034,7989100545,1103672377512,72880227346,141599735873]),
(3,2):([5313545633793,10353287102465,2709050621953,10566424854529,2993994858497,14595506831361],[2134617621504,2147483779077,2130438260738,4056630166532,4055531520001,4054986018818,8804078977030,2206975656208,557678862337,17871224963074,2203184054280,4160880721]),
}
def branch(ij,seq,st,ordinary):
 i,j=ij
 core=skeleton(D[i],D[j])
 bases=[core|full_union([pool[k] for k in seq])]
 bases.append(bases[-1]|full_union(st))
 bases.append(bases[-1]|full_union(ordinary))
 assert [len(b) for b in bases]==[413,737,1223]
 expected=[6,3,2 if ij==(1,3) else 3]
 eligible737=None
 for B,maxn in zip(bases,expected):
  assert all(min(sum(b>>j&1 for j in side) for side in (ptsx,ptsy))<4 for b in B)
  assert full_union(B)==B and all(b.bit_count()==9 for b in B)
  dom=orbit_domains(B)
  if len(B)>=737:
   projected=[all((o[0]&b).bit_count()<=5 for b in B) for o in T]
   assert not any(all(projected[i] for i in cl) for cl in C[4])
   if maxn==2:
    tri=[cl for cl in C[3] if all(dom[i] for i in cl)]
    assert len(tri)==1
    assert not any(all((a&b).bit_count()<=5 for a,b in combinations(t,2))
                   for t in product(*(dom[i] for i in tri[0])))
  sixw=[w for cl in C[6] if (w:=find_witness(cl,dom)) is not None]
  assert len(sixw)==(36 if len(B)==413 else 0)
  if len(B)==413:
   # Literal equivariant edge checks of all 36 simultaneously lifted witnesses.
   for L in sixw:
    Bnew=full_union(L)
    assert len(Bnew)==162 and not (Bnew&B)
    assert all((b&c).bit_count()<=5 for b,c in combinations(Bnew,2))
    assert all((b&c).bit_count()<=5 for b in Bnew for c in B)
  for n in range(6,0,-1):
   L=next((w for cl in C[n] if (w:=find_witness(cl,dom)) is not None),None)
   if L is not None:
    assert n==maxn and len(L)==n
    covered=literal_check(B,L)
    assert len(covered)==84*(len(B)+27*n)
    assert NFREE<=covered and (len(B)==413 or STAR<=covered)
    print(ij,"base",len(B),"liftable max-six trace systems",len(sixw),"exact max",n,
     "distinct six-sets with witness",len(covered),"nonempty domains",sum(map(bool,dom)),flush=True)
    break
  else:raise AssertionError("no witness")
 if ij in A:
  L,R=A[ij]
  X=full_union(L)
  assert all(b.bit_count()==9 and (b&((1<<27)-1)).bit_count()==1 and
             sum(b>>i&1 for i in ptsx)==sum(b>>i&1 for i in ptsy)==4 for b in X)
  assert len(X)==162 and not (X&bases[0])
  assert len(R)==12 and all(len(orb(r))==27 for r in R)
  new=full_union(R)
  assert len(new)==324 and not (new & (X|bases[0]))
  assert len(X|bases[0])==575 and len(new|X|bases[0])==899
  assert full_union(new|X|bases[0])==new|X|bases[0]
  covered=literal_check(bases[0],L+R)
  assert len(covered)==75516 and (NFREE|STAR)<=covered
  assert all(sum((s&b)==s for b in new|X|bases[0])==1 for s in NFREE|STAR)
  assert len(A)==7
  profiles=Counter((sum(r>>j&1 for j in range(27)),sum(r>>j&1 for j in ptsx),sum(r>>j&1 for j in ptsy)) for r in R)
  print(ij,"redesigned profiles",sorted(profiles.items()),flush=True)
  print(ij,"redesigned 899 witness, distinct six-sets",len(covered),
        "covered nonfree",len(NFREE),"covered stabilized-five-star",len(STAR),flush=True)

for idx,seq,st,ordinary in zip(IDs,rows,adds,mores):
 branch(tuple(idx),seq,st,ordinary)
