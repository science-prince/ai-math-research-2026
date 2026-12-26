from pathlib import Path
import hashlib,json,itertools,math
from functools import lru_cache
from collections import defaultdict,Counter
Q=Path(__file__).resolve().parent
T,S=1000000,10**15
S2,S4,S6=S**2,S**4,S**6
DEN=720*S6
receipt=json.loads((Q/"experiment-v835-actual.json").read_bytes())
payload=(Q/"cases-v835.txt").read_bytes()
assert hashlib.sha256(payload).hexdigest()==receipt["ledger"]["sha256"] and receipt["exit"]==0
groups=defaultdict(dict)
for line in payload.decode().splitlines():
 a=line.split()
 v,k,action,path,n=int(a[0]),int(a[1]),a[2],int(a[3]),int(a[4])
 assert k in (2,3) and action in "SCUE" and len(a)==5+2*k and path not in groups[v,k]
 z=list(map(int,a[5:]))
 groups[v,k][path]=(action,n,[(z[i],z[i+1]) for i in range(0,len(z),2)])
def normalize(b):
 l,h=map(list,zip(*b))
 for j in range(len(l)-2,-1,-1):h[j]=min(h[j],h[j+1])
 l[0]=max(l[0],math.isqrt(max(0,4_000_000-h[1]**2)))
 l[1]=max(l[1],math.isqrt(max(0,4_000_000-h[0]**2)))
 for j in range(1,len(l)):l[j]=max(l[j],l[j-1])
 return list(zip(l,h))
def is_empty(b):
 return any(a>h for a,h in b) or b[0][1]**2+b[1][1]**2<4_000_000
@lru_cache(None)
def c6(k):
 x=k*3141592654
 return DEN-360*x**2*S4+30*x**4*S2-x**6
@lru_cache(None)
def gate(a,b):
 hi,lo=500001,0
 while hi-lo>1:
  k=(hi+lo)//2
  c=c6(k)
  if all((r*r+s*s-4_000_000)*DEN<=2*r*s*c for r in a for s in b):
   lo=k
  else:hi=k
 return lo
def mtx(v,box):
 a=[(v,v)]+box
 return [[0 if i==j!=0 else gate(aa,bb) for j,bb in enumerate(a)] for i,aa in enumerate(a)]
def concrete_cycle(order,W):
 def edge(i,j):
  return W[order[i]][order[j]]-(T if j<i else 0)
 # Independent small enumeration rather than repeating the producer's Floyd recurrence.
 for length in range(2,8):
  for vert in itertools.combinations(range(7),length):
   first=vert[0]
   for p in itertools.permutations(vert[1:]):
    seq=(first,)+p
    score=sum(edge(i,j) for i,j in zip(seq,seq[1:]+seq[:1]))
    if score>0:return list(seq),score
 return None
def tuple_orders(k):
 states=[([0,k]+[0]*(6-k),())]
 for x in range(1,k):
  states=[(o[:i]+[x]+o[i:],inds+(i-1,)) for o,inds in states for i in range(1,len(o)+1)]
 assert len(states)==(6 if k==2 else 30)
 return states
def verify_partition(v,k,nodes):
 j=(v*v-4_000_000+v-1)//v
 assert j*v>=v*v-4_000_000 and j<2586 and 6*gate((v,v),(v,v))>T
 visited=set()
 def visit(path,box):
  assert path not in visited and path in nodes
  visited.add(path)
  typ,n,got=nodes[path];assert got==box
  assert len(box)==k
  if typ=="S":
   i,c=divmod(n,10000);assert 0<=i<k and box[i][0]<c<box[i][1]
   a=box.copy();b=box.copy();a[i]=(box[i][0],c);b[i]=(c,box[i][1])
   visit(2*path,a);visit(2*path+1,b)
  if typ=="E":assert is_empty(normalize(box))
 start=list(zip([1000,1414,1999][:k],[j]*k));visit(1,start)
 assert visited==set(nodes)
 return j
out=[];summary={};st=Counter()
for (v,k),nodes in sorted(groups.items()):
 j=verify_partition(v,k,nodes)
 print(f"partition V{v}, low={k}, {len(nodes)} records, {sum(x[0]=='U' for x in nodes.values())} unresolved")
 if (v,k) not in [(3330,2),(3330,3),(3500,3)]:continue
 results={}
 for path,(typ,n,box) in sorted(nodes.items()):
  rs={"type":typ,"arg":n,"raw":box}
  assert typ in ("C","S"),(v,k,path,typ)
  if typ=="C":
   b=normalize(box);assert not is_empty(b)
   W=mtx(v,b)
   assert all(W[i][j]==W[j][i] for i in range(k+1) for j in range(k+1))
   seq=[]
   for order,idx in tuple_orders(k):
    witness=concrete_cycle(order,W)
    assert witness is not None,(v,k,path,order)
    seq.append({"insert":idx,"order":order,"cycle":witness[0],"margin":witness[1]})
   st["closedBoxes"]+=1;st["orders"]+=len(seq)
   st["minMargin"]=min(st["minMargin"] or min(x["margin"] for x in seq), *(x["margin"] for x in seq))
   rs.update({"normal":b,"weights":W,"orders":seq})
  results[str(path)]=rs
 out.append({"v":v,"j":j,"low":k,"nodes":results})
assert (st["closedBoxes"],st["orders"])==(31,690),st
result=dict(verified=out,scope="Three exact anchored saturation regimes; root coverage over every real radial box, fixed cuts overlap only on their boundaries; exact integer sextic and independent simple-cycle enumeration; not Lean by itself",ledgerSHA256=receipt["ledger"]["sha256"],counts=dict(st))
(Q/"V837-INDEPENDENT-EXACT-REPLAY.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(json.dumps(dict(st),sort_keys=True))

