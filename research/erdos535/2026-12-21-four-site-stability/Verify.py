from itertools import product
from fractions import Fraction as Q
def tri(x,y,z):return 2*max(x,y,z)<x+y+z
p,q,r,s,a,b=7,6,7,4,10,7
assert all(tri(*t) for t in [(p,q,a),(r,s,a),(p,s,b),(q,r,b),(a*a+b*b,p*p+r*r,q*q+s*s),(a*b,p*r,q*s)])
assert 2*(a*a+b*b)==298>296==(p+r)**2+(q+s)**2
def check(p,q,r,s,a,b):
 x,y=p+r,q+s;m=max(x,y);A=(a-b)**2;D=2*m*m-x*x-y*y;C=x*x+y*y-2*(a*a+b*b);B=(p-r)**2+(q-s)**2;P=p*r+q*s-a*b;E=2*m*m-(a+b)**2
 assert E==A+D+C and B+4*P==C+2*A and 0<=A<=E and 0<=D<=E and 0<=B<=2*E and m*m-x*x<=E and m*m-y*y<=E
 return E,A,B
n=0
for p,q,r,s,a,b in product(range(1,8),repeat=6):
 if a*a+b*b<=min(p*p+r*r+2*q*s,q*q+s*s+2*p*r) and a*b<=p*r+q*s:check(p,q,r,s,a,b);n+=1
assert n==86471
for i in range(1,70):
 t=Q(i,70);a,b,m=1-t*t,2*t,1+t*t
 E,A,B=check(m/2,m/2,m/2,m/2,a,b)
 assert E==A==(a-b)**2 and B==0
 M2=4*(1+t*t);E=2*M2-8;B=(2*t)**2
 assert E==8*t*t==2*B and M2<8
print(n,'integer sextuples; 69 rhombi; 69 shifted squares; strict counterfixture')
