from itertools import product, combinations
from fractions import Fraction as F
from math import gcd,lcm,isqrt
import json,sys
Q4=((3,2,1,0),(2,4,2,0),(1,2,3,0),(0,0,0,4))
REVERSE=((3,2,1,0,4),(0,3,2,1,4))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def prim(v):
 g=gcd(*map(abs,v));assert g
 return tuple(x//g for x in v)
def as_int(v):
 d=lcm(*(F(x).denominator for x in v))
 return prim(tuple(int(F(t)*d) for t in v))
def sq(v):return sum(dot(w,v)*t for w,t in zip(Q4,v))/4
def ballrow(v,c,u):
 return as_int([dot(w,v)/2+(i+1)*c if i<3 else dot(w,v)/2 for i,w in enumerate(Q4)]+[-u-sq(v)])
def mat3(A):
 a,b,c=A
 return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def normal(A):
 return tuple((-1)**k*mat3([[r[j] for j in range(4) if j!=k] for r in A]) for k in range(4))
def initial(L,R):
 H=[]
 for i in range(4):
  a=[0,0,0,0]
  for s,t in [(-1,[0,0,0,L][i]),(1,-[1,1,1,R][i])]:
   a[i]=s;H.append(as_int(a+[t]))
 V={as_int(list(p)+[1]) for p in product((0,1),(0,1),(0,1),(L,R))}
 return V,H
def clip(V,H,cut):
 keep={v for v in V if dot(v,cut)<=0}
 ineg=[(v,dot(v,cut)) for v in keep if dot(v,cut)<0]
 ipos=[(v,dot(v,cut)) for v in V-keep]
 tight={p:{j for j,h in enumerate(H) if not dot(p,h)} for p in V}
 for a,ea in ipos:
  for b,eb in ineg:
   common=tight[a]&tight[b]
   if len(common)<3 or not any(any(normal([H[s] for s in bits])) for bits in combinations(common,3)):continue
   v=prim(tuple(ea*x-eb*y for x,y in zip(b,a)));assert v[-1]>0
   keep.add(v)
 return keep,H+[cut]
def build(L,R,theta,u,c,piv,j):
 V,H=initial(L,R)
 row=as_int([*theta[:3],F(-1),theta[3]])
 if j: row=tuple(-x for x in row)
 V,H=clip(V,H,row)
 for w in piv:
  row=ballrow([F(i,100000) for i in w],c,u)
  V,H=clip(V,H,row)
 return V,H
def check_complete(V,H):
 assert V and all(p[4]>0 for p in V)
 V=sorted(V)
 incidence=[]
 for p in V:
  ev=[dot(row,p) for row in H];assert max(ev)==0;incidence.append({i for i,v in enumerate(ev) if not v})
 tight_to_idx={};lines={}
 for j,A in enumerate(incidence):
  rank4=False
  for r in combinations(sorted(A),3):
   n=normal([H[i] for i in r])
   if not any(n):continue
   val=[dot(H[i][:4],n) for i in A]
   rank4=rank4 or any(val)
   if min(val)>=0 or max(val)<=0:lines.setdefault(r,[]).append(j)
  assert rank4
 for r,need in lines.items():
  have=[k for k,A in enumerate(incidence) if set(r)<=A]
  assert len(have)==2,(r,need,have)
 return len(lines)
def maxdiam(V,j):
 def coords(p):
  a,b,c,t,w=p
  return (3*a+2*b+c,-a+2*b+c,-a-2*b+c,-a-2*b-3*c,4*t),4*w
 W=sorted(map(coords,V));maxn,maxd=0,1;which=()
 for i,(a,x) in enumerate(W):
  for b,y in W[i:]:
   z=sum((a[k]*y-b[REVERSE[j][k]]*x)**2 for k in range(5)); w=(x*y)**2
   if z*maxd>maxn*w:maxn,maxd=z,w;which=(a,b)
 return F(maxn,maxd)

def run(data):
 side,L,R,u,c=(F(data[k]) for k in ["anchorLower","lowerT","upperT","lensRhs","lensCoeff"])
 theta=list(map(F,data["score"]))
 assert 8*c*c<=side*side and u==1-3*side*side/8 and R*R>u
 assert (side,L,R)==(F(1953,2000),F(-1,2),F(41,50)) and data["tangentDenom"]==100000
 out=[]
 for j,piv in enumerate(data["cuts"]):
  V,H=build(L,R,theta,u,c,piv,j)
  length=check_complete(V,H)
  M=maxdiam(V,j)
  assert M<F(499,500)
  bound=F((M*10**10).__ceil__(),10**10)
  print(j,"vertices",len(V),"incident lines",length,"squared maximum",M,"upward",bound,flush=True)
 # Exact polar-operator perturbation budget.
 ell,delta=F(49,50),F(1,1000)
 e=9*delta/8
 assert side*side/2-3*F(1,100)/2>F(4,9)
 assert (1+e)**2-3*ell*ell/8<=u
 assert F(999,1000)**2>F(499,500)
if __name__=="__main__":
 if len(sys.argv)==2:
  with open(sys.argv[1]) as f:run(json.load(f))
 else:run(json.load(sys.stdin))
