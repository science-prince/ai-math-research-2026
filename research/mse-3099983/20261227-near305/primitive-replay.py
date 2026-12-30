import sys
INPUT=open(sys.argv[1],encoding='utf-8').read()
import math,json,itertools as it
from fractions import Fraction as F
from sympy import primerange
D=json.loads(INPUT)
R=(1,2,4,5,34);C=(1,8,14,16,0);u,v=305,127
def ev(cs):
 cs=(0,)*(5-len(cs))+tuple(map(F,cs))
 return sum(c*u**(4-i)*v**i for i,c in enumerate(cs))
AR=sorted(ev(D['A'][i]) for i in R)
BR=sorted(ev(D['B'][j]) for j in C)
m=AR[0]
AR=[a-m for a in AR];BR=[b+m for b in BR]
den=math.lcm(*(z.denominator for z in AR+BR))
AI=[int(a*den*den) for a in AR];BI=[int(b*den*den) for b in BR]
truth=lambda n:n>=0 and math.isqrt(n)**2==n
g=math.gcd(*(math.isqrt(a+b) for a,b in it.product(AI,BI) if truth(a+b)))
assert all(x%(g*g)==0 for x in AI+BI)
A,B=[x//(g*g) for x in AI],[x//(g*g) for x in BI]
assert min(A)==0 and min(B)>=0 and len(set(A))==len(set(B))==5
matrix=[[math.isqrt(a+b) if truth(a+b) else None for b in B] for a in A]
falses=[(i,j,A[i]+B[j]) for i,j in it.product(range(5),repeat=2) if matrix[i][j] is None]
assert len(falses)==1
i,j,n=falses[0]
p=next(p for p in primerange(2,100) if n%p not in {x*x%p for x in range(p)})
assert p
known=[[360,19240,41535,79560,161928],[360,19240,41535,51480,161928]]
oldA=[q*q-360*360 for q in [360,24696,39060,81480,131460]]
def inv(A,B):
 diffs=[q-A[0] for q in A]+[q-B[0] for q in B]+[A[0]+B[0]]
 g=math.gcd(*diffs)
 x=[z//g for z in diffs[:5]];y=[z//g for z in diffs[5:10]]
 return min(x,y),max(x,y),diffs[10]//g
t=inv(A,B)
for oldB in known:
 assert t!=inv(oldA,sorted(q*q for q in oldB))
print('DATA',json.dumps({'A':A,'B':B,'matrix':matrix,'missing':falses[0],'floor':math.isqrt(n),'p':int(p),'m':int(n%p),'u':u,'v':v,'R':R,'C':C,'normalized-invariant':t,'scaling':['den',den,'g',g]}))
