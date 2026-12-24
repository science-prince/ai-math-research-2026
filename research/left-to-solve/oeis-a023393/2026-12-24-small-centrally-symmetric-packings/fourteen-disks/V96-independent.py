
import sys,json,itertools,math
X=json.loads(sys.argv[1]);T=10**6;P=3141592654;S=10**15
nRows=ng=nn=sw=angleCases=0;lowMargin=T
def lower(a,b,w):
 global nRows
 if not w:return
 assert 0<a<=b and 0<P*w<3141592653*T
 z=(P*w)**2
 assert (360*S**4*z-30*S**2*z*z+z**3)*a*b<=360*S**6*(4000000-(b-a)**2)
 nRows+=1
def cost(W,p,a,b):
 return 0 if a==b else W[p[a]][p[b]]-(T if a>b else 0)
def cg(W,p,c):
 return sum(cost(W,p,a,b) for a,b in zip(c,c[1:]+c[:1]))
def angular(C,W,p,R):
 global ng,sw,lowMargin
 ng+=1
 if C[0]=='C':
  m=cg(W,p,C[1]);assert m>0;lowMargin=min(lowMargin,m)
 else:
  _,x,cut,kids=C
  assert x in R
  kd=dict(kids);assert len(kd)==len(kids)
  R=R.copy();R.remove(x)
  for i in range(1,len(p)+1):
   pp=p[:i]+[x]+p[i:];z=max([0]+[cg(W,pp,[i]+[t+(t>=i) for t in q]) for q in cut])
   if z:sw+=1;lowMargin=min(lowMargin,z)
   else:angular(kd[i-1],W,pp,R)
def radix(B,L,H,Q):
 global nn,angleCases
 nn+=1;k=Q['k'];J=Q['J'];V=Q['v']
 L=L.copy();H=H.copy()
 for i in range(1,k):L[i]=max(L[i],L[i-1])
 for i in range(k-2,-1,-1):H[i]=min(H[i],H[i+1])
 f=lambda a:math.isqrt(max(0,a))
 L[0]=max(L[0],f(4000000-H[1]*H[1]))
 L[1]=max(L[1],L[0],f(4000000-H[0]*H[0]))
 for i in range(2,k):L[i]=max(L[i],L[i-1])
 assert B[1:3]==[L,H]
 t=B[0]
 if t=='E':
  assert any(l>h for l,h in zip(L,H)) or H[0]*H[0]+H[1]*H[1]<4000000
  return
 if t=='S':
  _,_,_,i,h,c,d=B
  assert L[i]<h<H[i]
  a=L.copy();b=H.copy();a[i]=h;b[i]=h
  radix(c,L,b,Q)
  radix(d,a,H,Q)
  return
 W=B[3] if t=='A' else B[5];Lo=L+[V];Hi=H+[V]
 assert W[0][0]==Q['d']
 for i,j in itertools.combinations(range(k+1),2):
  a=(i+1)%(k+1);b=(j+1)%(k+1)
  w=W[a][b];assert w==W[b][a]
  lower(Lo[i],Hi[j],w)
  lower(min(Hi[i],Hi[j]),Hi[j],w)
 if t=='P':
  assert W[B[3]][B[4]]>500000
  return
 angleCases+=1
 assert Q['seed']==[0,k]+[0]*(Q['m']-1)
 angular(B[4],W,Q['seed'],list(range(1,k)))
for Q in X:
 v=Q['v'];J=Q['J'];d=Q['d'];e=Q['e'];k=Q['k'];m=Q['m']
 assert k+m==7 and J*v>=v*v-4000000>(J-1)*v
 assert 6*d>T and 4*e>T
 lower(v,v,d);lower(1000,J,e);lower(J,J,e)
 radix(Q['T'],[1000]*k,[J]*k,Q)
print(json.dumps(dict(radius_milliradii_by_inner=[[q['v'],q['k'],q['m']] for q in X], radial_nodes=nn, angular_boxes=angleCases, angular_certificate_nodes=ng, exact_rows=nRows, reuse_cut_gaps=sw,minimum_positive_cycle_margin=lowMargin)))
