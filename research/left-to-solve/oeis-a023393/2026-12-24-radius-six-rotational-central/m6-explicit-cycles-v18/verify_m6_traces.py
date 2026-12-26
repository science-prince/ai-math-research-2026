import sys,base64,gzip,json,time
from collections import Counter
Data=json.loads(gzip.decompress(base64.b64decode(open(sys.argv[1],encoding='ascii').read().strip())))
P=3141592654;Den=1000000000000000
T={(a,b):k for a,b,k in Data["cells"]}
f=Counter()
for (a,b),k in T.items():
 y=k*P; xy=a*b
 assert a<=b and 0<k<=1000000 and 360*Den**6*(b-a)**2+360*Den**4*y**2*xy+y**6*xy<=360*Den**6*4000000+30*Den**2*y**4*xy
C=1000000
counts=Counter()
def look(a,b):
 f[a,b]+=1
 return T.get((a,b),0)
def w(L,H,i,j):
 if i>j:i,j=j,i
 return min(look(L[i],H[j]),look(min(H[i],H[j]),H[j]))
def graph(indices,labels,M,todo,trace,L,H):
 assert len(indices)==len(set(indices))==len(labels)
 assert all(0<=i<14 for i in indices)
 assert Counter(labels)==Counter(todo)
 assert all(len(row)==len(M) for row in M)
 for i,li in enumerate(labels):
  for j,lj in enumerate(labels):
   if i==j:continue
   assert 0<=li<len(M) and 0<=lj<len(M[li])
   assert M[li][lj]<=w(L,H,indices[i],indices[j])
   counts["matrix_comp"]+=1
 d=tuple(ord(x)-65 for x in trace);st=0
 def replay(p,done):
  nonlocal st
  l=d[st];st+=1
  counts["trace_nodes"]+=1
  if l:
   path=d[st:st+l];st+=l
   assert all(0<=i<len(p) for i in path)
   weight=sum((M[p[i]][p[j]]-(C if j<i else 0)) if i!=j else 0 for i,j in zip(path,path[1:]+path[:1]))
   assert weight>0
   counts["explicit_positive_cycles"]+=1
   counts["linear_weight_terms"]+=l
   return
  counts["internal_orders"]+=1
  a=todo[done];last=None
  for i in range(1,len(p)+1):
   q=p[:i]+(a,)+p[i:]
   if q==last:continue
   last=q
   replay(q,done+1)
 replay((todo[0],),1)
 assert st==len(d)
 counts["trace_bytes"]+=st
def walk(L,H,node):
 counts["radial_nodes"]+=1
 t,*h=node
 if t=="r":
  assert H[0]**2+H[1]**2<4000000
  counts["radial_cuts"]+=1
 elif t=="a":
  s,n,u,v=h;n+=2
  assert len(u)==len(v)==n and s+n<=14 and sum(u)+sum(v)>C
  for i in range(n):
   for j in range(n):
    if i!=j:
     assert u[i]+v[j]<=w(L,H,i+s,j+s)
     counts["dual_comparisons"]+=1
  counts["dual_leaves"]+=1
 elif t=="h":
  graph(*h,L,H)
  counts["graph_leaves"]+=1
 elif t=="s":
  i,p,l,r=h
  walk(L,[min(a,p) if j<=i else a for j,a in enumerate(H)],l)
  walk([max(a,p) if i<=j else a for j,a in enumerate(L)],H,r)
 else:assert False
h=time.time()
walk([1000]*8+[5013]*6,[4216]*8+[5013]*6,Data["tree"])
print(json.dumps(dict(counts, table_rows=len(T), useful_rows=sum(1 for a in T if f[a]), seconds=time.time()-h)))
