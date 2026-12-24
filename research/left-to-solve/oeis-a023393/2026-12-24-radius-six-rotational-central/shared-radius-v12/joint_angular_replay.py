import sys,json,gzip,base64,math,time
from collections import Counter
from itertools import combinations
from functools import lru_cache
D=json.loads(gzip.decompress(base64.b64decode(open(sys.argv[1],encoding='ascii').read().strip())))
C=10**6; X=10**15;P=3141592654
P2=360*X**6;P4=360*X**4;P6=30*X**2
start=time.monotonic();cnt=Counter();ME=0
@lru_cache(None)
def angle(a,b):
 if b-a>=2000:return 0
 assert 0<a<=b and b>=2000
 q=max(0,int(math.acos((a*a+b*b-4000000)/(2*a*b))*C/math.pi)-1)
 q=min(q,500000)
 while q:
  y=(q*P)**2;ab=a*b
  if P2*(b-a)**2+P4*y*ab+y**3*ab<=P2*4000000+P6*y*y*ab:return q
  q-=1
 return 0
def joint(a,b,H,J):
 if min(H,J)<2000 or a>b:return 0
 xs={a,b}
 for z in [H-2000,J-2000]:
  if a<z<b:xs.add(z)
 return min(angle(x,H)+angle(x,J) for x in xs)
def check(labels,M,todo,L,H):
 global ME
 k=len(M); rep=[labels.index(i) for i in range(k)]
 A={}
 for i,j,z in combinations(range(k),3):
  ai,b,c=rep[i],rep[j],rep[z]
  h=joint(L[ai],min(H[ai],H[b],H[c]),H[b],H[c])
  if h>M[i][j]+M[i][z]:
   A[i,j,z]=h;A[i,z,j]=h
   cnt["strengthened_unordered_triples"]+=1
   ME=max(ME,h-M[i][j]-M[i][z])
   assert h<=2*C
 cnt["graphs"]+=1
 if A:cnt["graphs_with_joint_margin"]+=1
 def run(uses):
  base="joint" if uses else "ordinary"
  assert todo
  def rec(B,p,k):
   cnt[base+"_prefixes"]+=1
   if k==len(todo):raise ValueError("unexpected feasible order")
   n=len(p);x=todo[k]; weights=[M[x][z] for z in p];last=None
   for g in range(1,n+1):
    s=p[:g]+(x,)+p[g:]
    if s==last:continue
    last=s
    l=[weights[j]-(C if j>=g else 0) for j in range(n)]
    r=[weights[j]-(C if j<g else 0) for j in range(n)]
    if any(r[i]+B[i][j]+l[j]>0 for i in range(n) for j in range(n)):
     cnt[base+"_simple_cuts"]+=1;continue
    v=[max(B[i][j]+l[j] for j in range(n)) for i in range(n)]
    u=[max(r[j]+B[j][i] for j in range(n)) for i in range(n)]
    E=[list(max(B[i][j],v[i]+u[j]) for j in range(n)) for i in range(n)]
    F=[E[i][:g]+[v[i]]+E[i][g:] for i in range(n)]
    mat=F[:g]+[u[:g]+[0]+u[g:]]+F[g:]
    fail=False
    if uses:
     for o in range(n+1):
      for i in range(n+1):
       if i==o:continue
       for j in range(n+1):
        if i==j or j==o or (g!=i and g!=j and g!=o):continue
        c=A.get((s[o],s[i],s[j]),0)
        if not c:continue
        wt=c-C*((o<i)+(j<o))
        if wt<=mat[i][j]:continue
        if mat[j][i]+wt>0:
         cnt["joint_additional_cuts"]+=1;fail=True;break
        ll=[mat[t][i]+wt for t in range(n+1)];rr=mat[j][:]
        for e in range(n+1):
         for f in range(n+1):
          mat[e][f]=max(mat[e][f],ll[e]+rr[f])
       if fail:break
      if fail:break
    if not fail:rec(mat,s,k+1)
  rec([[0]],(todo[0],),1)
 run(False);run(True)
def walk(x,L,H):
 if x[0]=='g':check(*x[1:],L,H);return
 if x[0]!='s':return
 _,i,p,l,r=x
 walk(l,L,[min(e,p) if j<=i else e for j,e in enumerate(H)])
 walk(r,[max(e,p) if j>=i else e for j,e in enumerate(L)],H)
walk(D['tree'],[1000]*8+[5013]*6,[4216]*8+[5013]*6)
print(json.dumps(dict(cnt,max_tick_margin=ME,angle_rows=angle.cache_info().currsize,time=time.monotonic()-start)))
