from itertools import combinations, permutations
from collections import Counter,deque
import sys,time,json,hashlib
n,k=(int(x) for x in sys.argv[1:3])
V=list(combinations(range(n),k)); idx={v:i for i,v in enumerate(V)}
adj=[{j for j,y in enumerate(V) if len(set(x)&set(y))==k-1} for x in V]
N=len(V)
def canon(r):i=r.index(min(r));return r[i:]+r[:i]
def hams(u):
 s=min(adj[u])
 def rec(p,t):
  if not t:
    if s in adj[p[-1]]:yield tuple(p)
  else:
   for v in sorted(t&adj[p[-1]]):yield from rec(p+[v],t-{v})
 return list(rec([s],adj[u]-{s}))
Rs=[[r for r in hams(u) if r[1]<r[-1]] for u in range(N)]
if any(not r for r in Rs): print('empty links');sys.exit()
mask=[(1<<len(R))-1 for R in Rs]
graphsym=[]
S0=set(V[0]);S1=set(range(n))-S0
for x in permutations(sorted(S0)):
 for y in permutations(sorted(S1)):
  p=x+y
  graphsym.append([idx[tuple(sorted(p[j] for j in v))] for v in V])
if 2*k==n:
 g=[idx[tuple(sorted(set(range(n))-set(v)))] for v in V]
 p=tuple(range(k,n))+tuple(range(k))
 h=[g[idx[tuple(sorted(p[j] for j in v))]] for v in V]
 graphsym += [[h[j] for j in a] for a in graphsym]
roots=[]
for i,r in enumerate(Rs[0]):
 if r==min(canon(t) for p in graphsym for t in [tuple(p[j] for j in r),tuple(p[j] for j in r[::-1])]):roots.append(i)
G=[{} for _ in range(N)]; bag={}
for u in range(N):
 for v in sorted(adj[u]):
  B=Counter()
  a=[]
  for i,r in enumerate(Rs[u]):
   q=r.index(v);q=tuple(sorted((r[q-1],r[(q+1)%len(r)])))
   B[q]|=1<<i
   a.append(q)
  bag[u,v]=B
  G[u][v]=a
memo={}
for u in range(N):
 for v in adj[u]:
  memo[u,v]=[bag[v,u][(p,q)] for p,q in G[u][v]]
arcs=[(u,v) for u in range(N) for v in sorted(adj[u])]
ac=0; nodes=0; mt=0
lut={}
def bits(x):
 while x:
  i=x&-x; x-=i;yield i.bit_length()-1
def filteruv(u,v,x,y):
 # returns set of u options supported by v
 z=0
 for i,ms in enumerate(memo[u,v]):
  if (x>>i)&1 and ms&y:z|=1<<i
 return z

def solve(x,q,trail):
 global ac,nodes,mt
 nodes+=1
 q=deque(q)
 while q:
  u,v=q.popleft();ac+=1
  z=filteruv(u,v,x[u],x[v])
  if x[u]!=z:
   if not z:return 0
   x[u]=z
   q.extend((w,u) for w in sorted(adj[u]) if w!=v)
 todo=[u for u in range(N) if x[u]>0 and x[u]&(x[u]-1)]
 if not todo:
  R=[Rs[u][v.bit_length()-1] for u,v in enumerate(x)]
  tri=tuple(sorted({tuple(sorted((u,v,r[(i+1)%len(r)]))) for u,r in enumerate(R) for i,v in enumerate(r)}))
  sols.append(tri)
  return 1
 u=min(todo,key=lambda u:(x[u].bit_count(),-sum(x[v].bit_count() for v in adj[u]),u))
 total=0
 for i in bits(x[u]):
  y=x.copy(); y[u]=1<<i
  total+=solve(y,[(v,u) for v in sorted(adj[u])],trail+[i])
 return total
print('N',N,'local unoriented Hamilton cycles',len(Rs[0]),'root orbits',len(roots),flush=True)
total=0;alls=set()
def gs(r):
 r=canon(r);return min(r,canon(r[::-1]))
for root in roots:
 x=mask.copy();x[0]=1<<root
 sols=[]
 z=solve(x,arcs,[root])
 orb=len({gs(tuple(p[j] for j in Rs[0][root])) for p in graphsym})
 print('root',root,'orbit',orb,'search nodes',nodes,'arc checks',ac,'labelled normalized',z,flush=True)
 assert z==len(set(sols))
 for F in sols:
  for p in graphsym:
   alls.add(tuple(sorted(tuple(sorted(p[j] for j in a)) for a in F)))
 total+=z*orb
print('labelled',total,'checked',len(alls),flush=True)
assert len(alls)==total
if total<=15000:
 P=[]
 for x in permutations(range(n)):
  p=[idx[tuple(sorted(x[j] for j in v))] for v in V]
  P.append(p)
  if 2*k==n:P.append([g[j] for j in p])
 todo=set(alls);c=Counter(); reps=[]
 while todo:
  F=min(todo);S={tuple(sorted(tuple(sorted(p[j] for j in a)) for a in F)) for p in P}
  assert S<=todo
  todo-=S;c[len(S)]+=1;reps.append(F)
 print('class sizes to counts',c,flush=True)
 raw=json.dumps(sorted(alls),separators=(',',':')).encode()
 print('canonical sorted face catalog SHA-256:',hashlib.sha256(raw).hexdigest())
 if '--emit' in sys.argv[3:]:
  print(json.dumps({'maps': sorted(alls), 'representatives': reps}, separators=(',',':')))
