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
cases={37:[2,4,11,15,16,18,19,21,22,26,33,35,0],1873:[918,1193,1220,1495,0]}
for r,marks in cases.items():
 bits=[int(z) for z in bin(r)[2:]]
 out=[]
 for t in marks:
   rem=xp(r,t,bits);invv=inv(r,t,rem)
   if t: assert invv is not None
   else: assert invv is None
   out.append((t,rem,invv))
 print(json.dumps({"r":r,"bits":bits,"marks":out}))
