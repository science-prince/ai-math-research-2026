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

base=[[5,[4]],[7,[6]],[17,[4,13,16]],[31,[26]],[37,[36]],[43,[42]],[47,[46]],[71,[70]],[73,[9,65]],[109,[108]],[131,[130]],[137,[10,127]],[139,[43,138]],[151,[33,150]],[163,[59]],[173,[80,93]],[179,[178]],[181,[19,162]],[193,[85]],[197,[196]]]
R0=[5,7,11,13,17,19,23,29,31,37,41,43,47,53]
R={r:set(a) for r,a in base}
L,H=576,11180670
def count(rs):
 bounds=[]
 for r in rs:
   a=R.get(r,set())
   if r in R0:a=a|{0}
   inv24=pow(24,-1,r);bounds.append((r,[(x-25)*inv24%r for x in a]))
 def I(i,mod,v):
   if i==len(bounds): return (H-v)//mod-(L-1-v)//mod
   r,lanes=bounds[i]; u=pow(mod,-1,r)
   ret=I(i+1,mod,v)
   for lane in lanes:
      r0=v+mod*((lane-v)*u%r)
      ret-=I(i+1,mod*r,r0)
   return ret
 return I(0,1,0)
print("exact no grid scan:",count(R0),count(R0+[71,73]),count(R0+[71,73,137]))
want=lambda p: p>1 and all(p%k for k in range(2,int(p**.5)+1))
qs=[25+24*i for i in range(512,576) if want(25+24*i)]
print("old64 hit library",[(q,[r for r,a in R.items() if q%r in a]) for q in qs if any(q%r in a for r,a in R.items())])
from fractions import Fraction
ratio=Fraction(1,1)
for r,a in R.items():
 if r>53:ratio*=Fraction(r-len(a),r)
print("period gross extra factor",float(ratio))
