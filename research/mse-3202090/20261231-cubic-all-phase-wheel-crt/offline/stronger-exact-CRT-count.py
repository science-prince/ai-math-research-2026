import json
def mul(r,t,P,Q):
 a,b,c=P;d,e,f=Q
 h=b*f+c*e
 k=c*f
 return [(a*d+t*h)%r,(a*e+b*d+h+t*k)%r,(a*f+b*e+c*d+k)%r]
def xp(r,t,bits):
 P=[1,0,0]
 for b in bits:
   P=mul(r,t,P,P)
   if b:P=mul(r,t,P,[0,1,0])
 return P
def inv(r,t,R):
 R=list(R);R[1]=(R[1]-1)%r
 cols=[mul(r,t,R,[int(i==j) for i in range(3)]) for j in range(3)]
 a=[[cols[j][i] for j in range(3)]+[int(i==0)] for i in range(3)]
 for j in range(3):
   i=next((i for i in range(j,3) if a[i][j]!=0),None)
   if i is None: return None
   a[j],a[i]=a[i],a[j]; z=pow(a[j][j],-1,r)
   a[j]=[(k*z)%r for k in a[j]]
   for i in range(3):
     if i!=j:
       z=a[i][j];a[i]=[(x-z*y)%r for x,y in zip(a[i],a[j])]
 I=[a[i][-1] for i in range(3)]
 assert mul(r,t,R,I)==[1,0,0]
 return I
from math import gcd
from itertools import combinations
rs=[5,7,11,13,17,19,23,29,31,37,41,43,47,53]
newphas=[(17,4,12,[12,14]),(17,13,12,[3,5]),(31,26,6,[30,10])]
for r,a,d,ts in newphas:
  g=2
  while any(pow(g,i,r)==1 for i in range(1,r-1)):g+=1
  fs=[]; n=r-1
  for p in range(2,r):
    if n%p==0:
      fs.append((r-1)//p)
      while n%p==0:n//=p
  v=[]
  for t in ts:
    rem=xp(r,t,[int(i) for i in bin(r)[2:]])
    U=inv(r,t,rem)
    assert U is not None
    v.append([t,U])
  assert pow(a,d,r)==1 and {((pow(a,j,r)-a)%r) for j in range(d) if j%6 in (2,4)}==set(ts)
  print("all-phase",r,a,d,g,fs,v)
A={r:{0} for r in rs}
for r in [5,7,17,37,43,47]: A[r].add(r-1)
B={r:set(v) for r,v in A.items()}
for r,a,d,ts in newphas:B[r].add(a)
L,H=576,11180670
def count(av):
  def I(i,mod,v):
    if i==len(rs): return (H-v)//mod-(L-1-v)//mod
    r=rs[i]; u=pow(mod,-1,r); inv24=pow(24,-1,r)
    value=I(i+1,mod,v)
    for a in av[r]:
      lane=(a-25)*inv24%r
      gamma=v+mod*(((lane-v)*u)%r)
      value-=I(i+1,mod*r,gamma)
    return value
  return I(0,1,0)
X=count(A);Y=count(B)
print("wheel exact arithmetic",X,Y,X-Y)
q=[25+24*j for j in range(512,576)]
prime=lambda q: q>1 and all(q%d for d in range(2,int(q**.5)+1))
hit=lambda av,q:any(q%r in av[r] for r in rs)
print("old64 extra for strong all-phase", [a for a in q if prime(a) and hit(B,a) and not hit(A,a)])
