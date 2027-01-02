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
R=[5,7,11,13,17,19,23,29,31,37,41,43,47,53]
good=[]
for r in R:
 bits=[int(z) for z in bin(r)[2:]]
 c=inv(r,2,xp(r,2,bits))
 assert (c is None)==any((a*a*a-a-2)%r==0 for a in range(r))
 if c is not None: good.append((r,c))
print("F2 nonroot packet",good)
def count(lo,hi,extras):
 E=set(extras)
 def I(i,mod,val):
   if i==len(R): return (hi-val)//mod-(lo-1-val)//mod
   d=R[i];z=pow(mod,-1,d); inv24=pow(24,-1,d)
   off=-25*inv24 %d
   good=I(i+1,mod,val)
   good-=I(i+1,mod*d,val+mod*((off-val)*z%d))
   if d in E:
     off2=-26*inv24%d
     good-=I(i+1,mod*d,val+mod*((off2-val)*z%d))
   return good
 return I(0,1,0)
bounds=(576,11180670)
old=count(*bounds,[]);new=count(*bounds,[r for r,_ in good]);print("exact no-q-iteration wheel",old,new,old-new)
jExisting=list(range(512,576))
prime=lambda q: q>1 and all(q%d for d in range(2,int(q**0.5)+1))
qp=[25+24*j for j in jExisting if prime(25+24*j)]
print("same64 only",len(qp),[(q,[r for r,_ in good if q%r==r-1]) for q in qp if any(q%r==r-1 for r,_ in good)])
