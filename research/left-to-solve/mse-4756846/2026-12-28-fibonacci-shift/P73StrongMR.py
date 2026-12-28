"""Independent exact construction and strong Miller–Rabin for F(743) quotient; not a prime proof."""
import hashlib,sys,time
from math import gcd
sys.set_int_max_str_digits(0)
def fib_pair(n):
 if n==0:return 0,1
 a,b=fib_pair(n//2)
 c=a*(2*b-a);d=a*a+b*b
 return (d,c+d) if n%2 else (c,d)
n,p=743,73
a,b=fib_pair(n)
# Homogeneous polynomial, rather than division of powered integers.
N,s=1,1
for j in range(1,p):
 s*=-b;N=a*N+s
assert N*(a+b)==a**p+b**p
digest=hashlib.sha256(format(N,'x').encode()).hexdigest()
assert digest=='e477d9755f9700b4e60bd29d497ee6655a13f5a4e1465d0f72bc5d4c4fa64a51'
print('CONSTRUCT',p,n,N.bit_length(),len(str(N)),digest,'dec-sha',hashlib.sha256(str(N).encode()).hexdigest(),flush=True)
v=N-1;d=v;k=0
while d%2==0:
 d//=2;k+=1
print('v2(N-1)',k,'v2(N+1)',((N+1)&(-(N+1))).bit_length()-1,flush=True)
for A in [3,5]:
 t0=time.monotonic()
 assert gcd(A,N)==1
 x=pow(A,d,N)
 b0=hashlib.sha256(format(x,'x').encode()).hexdigest()
 j=0
 if x!=1:
  while x!=N-1 and j+1<k:
   x=(x*x)%N;j+=1
  assert x==N-1
 print('STRONG_MR',A,'index',j,'first_residue_hex_sha',b0,'seconds',round(time.monotonic()-t0,5),flush=True)
print('Independent Python bigint strong tests pass; no primality certificate.',flush=True)
