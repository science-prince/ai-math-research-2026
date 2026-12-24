import sys,base64,gzip,json,time
from collections import Counter
Data=json.loads(gzip.decompress(base64.b64decode(sys.argv[1])))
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
def graph(labels,M,todo):
 assert Counter(labels)==Counter(todo)
 def rec(A,p,q):
  counts["graph_states"]+=1
  assert len(q)>0
  x=q[0];n=len(p); seen=set()
  for g in range(n+1):
   a=p[:g]+[x]+p[g:]
   tup=tuple(a)
   if tup in seen:continue
   seen.add(tup)
   if n==0:
    rec([[0]],a,q[1:])
    continue
   L=[M[p[i]][x]-(C if i>=g else 0) for i in range(n)]
   R=[M[x][p[i]]-(C if i<g else 0) for i in range(n)]
   U=[max(A[i][j]+L[j] for j in range(n)) for i in range(n)]
   V=[max(R[j]+A[j][i] for j in range(n)) for i in range(n)]
   if any(u+v>0 for u,v in zip(U,V)):
    counts["angular_cuts"]+=1
    continue
   B=[[0]*(n+1) for _ in range(n+1)]
   for i in range(n):
    ni=i+(i>=g);B[ni][g]=U[i];B[g][ni]=V[i]
    for j in range(n):
     nj=j+(j>=g)
     B[ni][nj]=max(A[i][j],U[i]+V[j])
   rec(B,a,q[1:])
 rec([],[],todo)
def walk(L,H,node):
 counts["radial_nodes"]+=1
 t,*h=node
 if t=="r":
  assert H[0]**2+H[1]**2<4000000
  counts["radial_cuts"]+=1
 elif t=="w":
  d=127850
  assert T[(5013,5013)]==d
  assert sum(d if l==5013 else max(0,min(d,2*look(l,5013)-d)) for l in L)>C
  counts["weighted_leaves"]+=1
 elif t=="v":
  s,j=h
  assert 0<=s<j<14
  assert sum(w(L,H,i,s+j-i) for i in range(s,j+1))>C
  counts["reverse_leaves"]+=1
 elif t=="c":
  s,j=h
  assert 0<=s<j<14 and H[j]-L[s]<2000
  K=j-s+1
  f1=w(L,H,s,j)
  if K%2==0:f1+=w(L,H,s+K//2-1,s+K//2)
  for i in range(s,j+1):
   q=i-s
   if 2*q+2<K:f1+=w(L,H,i,s+j-1-i)+w(L,H,i+1,s+j-i)
  assert f1>C
  counts["cycle_leaves"]+=1
 elif t=="p":
  i,j=h
  assert 0<=i<j<14 and 2*w(L,H,i,j)>C
  counts["pair_leaves"]+=1
 elif t=="t":
  i,j,k=h
  assert 0<=i<j<k<14 and w(L,H,i,j)+w(L,H,i,k)+w(L,H,j,k)>C
  counts["triangle_leaves"]+=1
 elif t=="g":
  labels,M,todo=h
  for i in range(14):
   for j in range(14):
    if i!=j:
     assert M[labels[i]][labels[j]]<=w(L,H,i,j)
     counts["matrix_comparisons"]+=1
  graph(labels,M,todo)
  counts["graph_leaves"]+=1
 elif t=="s":
  i,p,l,r=h
  walk(L,[min(a,p) if j<=i else a for j,a in enumerate(H)],l)
  walk([max(a,p) if i<=j else a for j,a in enumerate(L)],H,r)
 else:assert False
h=time.time()
walk([1000]*8+[5013]*6,[4216]*8+[5013]*6,Data["tree"])
print(json.dumps(dict(counts, table_rows=len(T), useful_rows=sum(1 for a in T if f[a]), seconds=time.time()-h)))
