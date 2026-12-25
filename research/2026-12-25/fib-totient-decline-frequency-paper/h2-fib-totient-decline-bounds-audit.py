from fractions import Fraction as Q
from math import gcd,isqrt,prod
Y=100001;R=8000
SCALE=10**10;OUT=10**8;G=Q(1618034,10**6)
assert (2*G-1)**2>5
assert 2**16<Y and sum((Q(9)**j/prod(range(1,j+1)) for j in range(30)),start=Q(0))>R
tail=Q(R,(Y-1)*16)+Q(44,R)
assert tail==Q(21,2000)
sieve=bytearray(b'\1')*(Y+1);sieve[:2]=b'\0\0'
for d in range(2,isqrt(Y)+1):
 if sieve[d]:sieve[d*d::d]=b'\0'*((Y-d*d)//d+1)
pr=[i for i in range(2,Y+1) if sieve[i]]
def factors(n):
 xs=[]
 for p in pr:
  if p*p>n:break
  if n%p:continue
  xs.append(p)
  while not n%p:n//=p
 if n>1:xs.append(n)
 return xs
def fm(n,p):
 a,b=0,1
 for z in bin(n)[2:]:
  c=a*(2*b-a)%p;d=(a*a+b*b)%p
  a,b=(d,(c+d)%p) if z=='1' else (c,d)
 return a
def mat_fib(n,p):
 def mul(x,y):
  a,b,c,d=x;e,f,g,h=y
  return ((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p)
 acc=(1,0,0,1);power=(1,1,1,0)
 while n:
  if n&1:acc=mul(acc,power)
  power=mul(power,power);n//=2
 return acc[1]
def rank(p):
 if p in (2,3,5): return {2:3,3:4,5:5}[p]
 n=p-(1 if pow(5,(p-1)//2,p)==1 else -1)
 assert fm(n,p)==0
 for t in factors(n):
  while n%t==0 and not fm(n//t,p): n//=t
 assert fm(n,p)==0 and all(fm(n//t,p) for t in factors(n))
 return n
PR=[(p,rank(p)) for p in pr]
from hashlib import sha256
import json
assert len(PR)==9592 and all(mat_fib(r,p)==0 and all(mat_fib(r//q,p) for q in factors(r)) for p,r in PR)
linear=0
for p,r in PR:
 if p>10001:break
 a,b=0,1
 for j in range(1,r+1):
  a,b=b,(a+b)%p
  assert (a==0)==(j==r)
 linear+=1
assert linear==1229
print('PRIME_RANKS',len(PR),'matrix_reverified',len(PR),'linear_crosscheck',linear,'SHA',sha256(json.dumps(PR,separators=(',',':')).encode()).hexdigest())
def up(a,b):return (a+b-1)//b
Glo=Q(1618033,10**6); assert (2*Glo-1)**2<5
def loglower(x):
 t=(x-1)/(x+1)
 return 2*sum((t**(2*i+1)/(2*i+1) for i in range(5)),start=Q(0))
def mc(x,w):
 if x<=1:return Q(0)
 g=1-w/loglower(x)
 return max(Q(0),g)
def down(g):return g.numerator*OUT//g.denominator
for M in (120,7560):
 byD={}; remainD={}; sup={}
 for p,r in PR:
  d=gcd(r,M);ww=up(SCALE,(p-1)*r);byD[d]=byD.get(d,0)+ww
  if d==r:sup[r]=sup.get(r,Q(1))*Q(p-1,p)
  else:remainD[d]=remainD.get(d,0)+ww
 def T(a,D):
  return Q(sum(d*w for d,w in D.items() if a%d==0),SCALE)+gcd(a,M)*tail
 Ys=[prod((f for r,f in sup.items() if a%r==0),start=Q(1)) for a in range(M)]
 lb=0;uc=0;upNo=0
 for a in range(M):
  A,D=Ys[(a+1)%M],Ys[a]
  Z,W=T(a,remainD),T((a+1)%M,remainD)
  lb+=down(max(mc(1/(G*A),T(a,byD)),mc(D/(G*A),Z)))
  co=A/D
  unit=max(co,1/co)
  uc+=down(mc(Glo/unit,Z+W))
  upNo+=down(mc(Glo*co,W))
 print(M,lb,uc,upNo,OUT*M,'lower',lb/(OUT*M),'upper',min(1-upNo/(OUT*M),(1-uc/(OUT*M))/2))
 if M==120: assert upNo==7017025377 and Q(OUT*M-upNo,OUT*M)<Q(4153,10000)
 if M==7560: assert lb==174690564712 and Q(lb,OUT*M)>Q(231,1000)
