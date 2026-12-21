from math import comb, prod
from fractions import Fraction as F
from functools import cache

def C(n,k): return comb(n,k) if 0<=k<=n else 0
@cache
def binrows(r,c,d):
 if c==0:return C(r-1,d)
 return sum(C(r,v)*binrows(r,c-1,d-v) for v in range(1,d+1))
@cache
def regrows(r,c,d):
 if c==0:return int(d==0)
 return sum(C(r,v)*regrows(r,c-1,d-v) for v in range(1,d+1))
@cache
def coeffs(r,h):
 c=r-1-h; den=r**r
 ns=[C(r,c)*C(r-1,t)*regrows(r,c,r-1-t) for t in range(r)]
 return F(sum((t+1)*v for t,v in enumerate(ns)),den), F(sum((r-t-1)*v for t,v in enumerate(ns)),(r-1)*den)


def data(r,s,b):
 w={(c,d):F(C(b,r-d),C(s-c,r-c)) for d in range(1,r) for c in range(1,d+1)}
 L=[F(0) for i in range(r-1)]; U=[F(0) for i in range(r)]
 for h in range(r-1):
  a=F(1)
  for d in range(r-1,h,-1):
   L[h]+=a*w[d-h,d]
   U[h]+=C(r,d-h)*binrows(r,d-h,d)*w[d-h,d]
   a*=F(d-h,r*(r-d+h+1))
 for h in reversed(range(r-1)):U[h]+=U[h+1]
 return L,U

def gates(r,s,b,diag_only=False):
 L,U=data(r,s,b)
 V=s-r+1
 J_max=F((r-1)*r**r,V)
 M0=(r-1)**(r-1)
 M1=(r-2)**(r-1)
 beta=r*L[0]
 cf=[F(0)];cj=[F(0)]
 for h in range(1,r-1):
  h0,hj=coeffs(r,h)
  cf.append(cf[-1]+h0*L[h]);cj.append(cj[-1]+hj*V*L[h])
 def optimized_upper(mass,f,j,remainder,m):
  # For a counterexample with m_F>=m, m_J/V<=min(J_max,mass-m)
  return (1-f)*m > remainder + max(F(0),j-1)*max(F(0),min(J_max,mass-m))
 def first(mass,f_add,m):
  return next((h for h in range(r-1) if optimized_upper(mass,cf[h]+f_add,cj[h],U[h+1],m)), None)
 diag=first(U[0],beta,M0)
 if diag is None:return None
 mask=first(U[1],0,M1)
 if diag_only:return diag,mask,None
 part=F(r**(r-1),V)
 for h in range(1,r-1):
  a=max(cf[h],cj[h])
  if U[h+1] < (1-a)*part:
   return diag,mask,(h,False)
  if mask is not None:
   exc=F((r-1)**2*(r-2),4*r)
   arx=max(cf[h]-exc*L[1],cj[h]-V*exc*L[1],F(r-2,2*(r-1))*V*L[1])
   if U[h+1]<(1-arx)*part:
    return diag,mask,(h,True)
 return None

def far(r,s):
 hi=1
 while gates(r,s,hi+1):hi+=1
 return hi

from itertools import combinations

def literal_charge(r):
 blocks=[list(range(r-1))]+[list(range(r-1+(i-1)*r,r-1+i*r)) for i in range(1,r+1)]
 allpts=[x for block in blocks for x in block]
 belonged={x:i for i,B in enumerate(blocks) for x in B}
 for omit in (0,1):
  q={B[0] for i,B in enumerate(blocks) if i!=omit}
  vals=[F(0) for _ in range(r-1)]
  n=0
  for T in combinations([x for x in allpts if x not in q],r-1):
   a=[1]+[0]*r
   for x in T:a[belonged[x]]+=1
   h=r-1-sum(x>0 for x in a[1:])
   if h==r-1: continue
   vals[h]+=F(a[omit],prod(r-x for j,x in enumerate(a) if j!=omit))
   n+=1
  assert all(vals[h]==coeffs(r,h)[omit] for h in range(r-1))
  print('literal compatible T',omit,n,'joint coefficients',vals)
literal_charge(5)
for b in range(2,7):print('rank 5, s=40, n',204+b,'gate',gates(5,40,b))

@cache
def expbounds(x,n=20):
 t=lo=F(1)
 for q in range(1,n+1): t*=x/q;lo+=t
 return lo, lo+t*x/(n+1)/(1-x/(n+2))

tot=new=intersection=unknown=0
new_r=[]
for r in range(5,17):
 nr=0
 for s in range(40,300):
  top=far(r,s)
  for b in range(2,top+1):
   n=r*(s+1)-1+b
   assert 2*n<2*s+3*(r-1)*s
   assert C(r*(s+1)-1,r) > C(n,r)-C(n-s,r)
   tot+=1
   if (r==5 and s>=138 and b<=1+(s+1)//6) or (s>=2*r*r+r-1 and b<=(s-r+1)//(2*r)):
    intersection+=1;continue
   a0,a1=expbounds(F(b,s-r+1));b0,b1=expbounds(F(r*r,s-r+1))
   if r*(a0-1)*b0>1:
    new+=1;nr+=1
   elif r*(a1-1)*b1<=1: intersection+=1
   else: unknown+=1
 new_r.append((r,nr))
print(tot,new,intersection,unknown,new_r)

assert (tot,new,intersection,unknown)==(30492,2135,28357,0)
