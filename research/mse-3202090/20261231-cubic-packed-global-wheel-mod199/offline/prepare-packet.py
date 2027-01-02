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
groups=[]
for spec in [{"r":5,"bad":[[4,2,[2]]]},{"r":7,"bad":[[6,2,[2]]]},{"r":17,"bad":[[4,4,[12,14]],[13,4,[3,5]],[16,2,[2]]]},{"r":31,"bad":[[26,6,[30,10]]]},{"r":37,"bad":[[36,2,[2]]]},{"r":43,"bad":[[42,2,[2]]]},{"r":47,"bad":[[46,2,[2]]]},{"r":71,"bad":[[70,2,[2]]]},{"r":73,"bad":[[9,6,[72,55]],[65,6,[72,16]]]},{"r":109,"bad":[[108,2,[2]]]},{"r":131,"bad":[[130,2,[2]]]},{"r":137,"bad":[[10,8,[90,126,128,27]],[127,8,[110,9,11,47]]]},{"r":139,"bad":[[43,6,[138,53]],[138,2,[2]]]},{"r":151,"bad":[[33,6,[150,85]],[150,2,[2]]]},{"r":163,"bad":[[59,6,[162,45]]]},{"r":173,"bad":[[80,4,[92,94]],[93,4,[79,81]]]},{"r":179,"bad":[[178,2,[2]]]},{"r":181,"bad":[[19,4,[161,163]],[162,4,[18,20]]]},{"r":193,"bad":[[85,6,[192,23]]]},{"r":197,"bad":[[196,2,[2]]]}]:
  r=spec['r']; cuts=[]; h=r-1;n=h
  for p in range(2,r):
    if n%p==0:
      cuts.append(h//p)
      while n%p==0:n//=p
  g=next(g for g in range(2,r) if pow(g,h,r)==1 and all(pow(g,k,r)!=1 for k in cuts))
  bits=[int(x) for x in bin(r)[2:]]
  rows=[]
  for a,ord,targets in spec['bad']:
    D=ord*6//gcd(ord,6)
    vals={(pow(a,e,r)-a)%r for e in range(D) if e%6 in (2,4)}
    assert vals==set(targets) and pow(a,D,r)==1
    L=(a-25)*pow(24,-1,r)%r
    assert (25+24*L)%r==a
    pack=[]
    for t in targets:
      v=inv(r,t,xp(r,t,bits))
      assert v is not None
      pack.append([t,v])
    rows.append([L,a,D,pack])
  groups.append([r,g,cuts,bits,rows])
print(json.dumps(groups,separators=(',',':')))
