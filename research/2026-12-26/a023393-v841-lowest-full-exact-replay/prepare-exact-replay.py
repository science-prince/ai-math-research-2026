from pathlib import Path
from collections import defaultdict,Counter
from functools import lru_cache
import hashlib,math,json
R=Path("lts-research-recovery")
O=R/"20261226-deeper-v841-independent-mixed-replay"
P=R/"20261226-deeper-v839-mixed-outer-probe/ledger-v839-mode0.txt"
Q=R/"20261226-deeper-v840-mixed-frontier-resume"
O.mkdir(exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def J(d):return (json.dumps(d,indent=2,sort_keys=True)+"\n").encode()
seed=p=P.read_bytes()
assert sha(p)=="e61c1bbd48666c796f3e33345ad42576eca9cc363a2f84f4b09918550b8aef22"
old=defaultdict(dict)
def load(z,d,skip):
 for l in z.decode().splitlines():
  f=l.split()
  a,b,t,n,s=int(f[0]),int(f[1]),f[2],int(f[3]),int(f[4])
  k=[int(x)for x in f[(7+skip):(21+skip)]]
  assert len(k)==14 and t in "SCUEN" and n>=1
  assert n not in d[a]
  d[a][n]={"end":b,"kind":t,"split":s,"box":list(zip(k[0::2],k[1::2]))}
load(p,old,0)
conds=[(3330,3360),(3360,3400),(3400,3440),(3440,3470),(3470,3500)]
assert set(old)=={x for x,_ in conds}
sources={"firstLedgerSHA256":sha(p),"continuations":{}}
allcells=[]
merged={}
def norm(B):
 l,h=map(list,zip(*B))
 for i in range(5,-1,-1):h[i]=min(h[i],h[i+1])
 for i in range(2):l[i]=max(l[i],math.isqrt(max(0,4_000_000-h[1-i]**2)))
 for i in range(1,7):l[i]=max(l[i],l[i-1])
 return list(zip(l,h))
S=10**15;T=10**6
D=720*S**6
@lru_cache(None)
def P6(t):
 x=t*3141592654
 return D-360*x**2*S**4+30*x**4*S**2-x**6
@lru_cache(None)
def gate(I,J):
 l,h=0,500001
 while h-l>1:
  t=(l+h)//2;p=P6(t)
  if all((a*a+b*b-4_000_000)*D<=2*a*b*p for a in I for b in J):l=t
  else:h=t
 return l
for a,b in conds:
 r=Q/f"frontier{a}-run1.ledger"
 A=json.loads((Q/f"frontier{a}-run1-actual.json").read_bytes())
 z=r.read_bytes()
 assert A["exit"]==0 and A["basis"]==[a,b] and A["actualLedger"]["sha256"]==sha(z)
 sources["continuations"][str(a)]={"sha256":sha(z),"receipt":sha((Q/f"frontier{a}-run1-actual.json").read_bytes())}
 ext=defaultdict(dict)
 load(z,ext,1);assert set(ext)=={a};ext=ext[a]
 prev=old[a]
 pending={n for n,z in prev.items() if z["kind"] in ("U","N")}
 assert pending and len(pending)<=10
 assert not(set(prev)-pending)&set(ext)
 for n in pending:assert prev[n]["box"]==ext[n]["box"]
 assert all(a["kind"] in ("C","S","E") for a in ext.values())
 cells={**prev,**ext}
 seen=set()
 def visit(n,B):
  assert n not in seen
  seen.add(n)
  x=cells[n];assert x["box"]==B and x["end"]==b
  kind=x["kind"]
  if kind=="S":
   k,d=divmod(x["split"],10000);assert 0<=k<7 and B[k][0]<d<B[k][1]
   A=B.copy();C=B.copy();A[k]=(B[k][0],d);C[k]=(d,B[k][1])
   visit(2*n,A);visit(2*n+1,C);return
  assert kind=="C",x
  N=norm(B)
  assert all(L<=H for L,H in N) and sum(H*H for L,H in N[:2])>=4_000_000
  tags=N+[(5013,5013)]
  assert all(L>=1000 for L,H in tags)
  G=[[(0 if i==j<7 else gate(f,g))for j,g in enumerate(tags)] for i,f in enumerate(tags)]
  assert all(G[i][j]==G[j][i] for i in range(8) for j in range(8))
  allcells.append({"band":[a,b],"path":n,"raw":B,"normalized":N,"gate":G})
 lo=[1000,1414,2358,2586,2828,3113,a]
 hi=[2358,2358,b,b,b,b,b]
 visit(1,list(zip(lo,hi)))
 assert seen==cells.keys()
 merged[str(a)]={"nodes":len(seen),"leaves":sum(x["kind"]=="C" for x in cells.values()),"radialSplits":sum(x["kind"]=="S" for x in cells.values()),"replaced":len(pending)}
assert len(allcells)==647 and sum(d["radialSplits"] for d in merged.values())==642
m={"sources":sources,"bands":merged,"coverage":"Five contiguous closed intervals; all exact closed radial branches (structural check); gate rows exact polynomial from raw radii and exterior fixed 5013; angle checks separate","closedBoxes":len(allcells),"splits":642,"cells":allcells}
(O/"GATE-MATRICES-AND-EXACT-COVER.json").write_bytes(J(m))
f=O/"gate-matrices.txt"
rows=[]
for x in allcells:
 row=[x["band"][0],x["path"],*[k for y in x["gate"] for k in y]]
 rows.append(" ".join(map(str,row)))
f.write_text("\n".join(rows)+"\n")
print(json.dumps({"coverage":merged,"closedBoxes":len(allcells),"splits":642,"gateMemo":gate.cache_info().currsize,"exactGateMatricesSHA256":sha(f.read_bytes())},sort_keys=True))

