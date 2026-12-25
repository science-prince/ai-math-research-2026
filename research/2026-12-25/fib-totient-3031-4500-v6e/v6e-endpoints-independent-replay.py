from pathlib import Path
from math import gcd,isqrt,prod
import hashlib,json,re

root=Path('lts-research-recovery/20261225-fib-stock-wider')
src=next((root/'v6d/proofs').glob('*.lean')).read_text()
assert hashlib.sha256(src.encode()).hexdigest()=='014a7932fbe619d28baceb8c1e39cd9d62c6c71fc7f52d4d178e14d674897f2a'
def nat(name):
    matches=re.findall(r'^private def '+name+r' : ℕ := (\d+)$',src,re.M)
    assert len(matches)==1
    return int(matches[0])
B=2000001
sieve=bytearray(b'\1')*(B+1);sieve[:2]=b'\0\0'
for p in range(2,isqrt(B)+1):
    if sieve[p]:sieve[p*p::p]=bytes((B-p*p)//p+1)
ps=[j for j in range(2,B+1) if sieve[j]]
def fib(n):
    if n==0:return 0,1
    x,y=fib(n//2);a,b=x*(2*y-x),x*x+y*y
    return (b,a+b) if n%2 else (a,b)
def calc(case,n,Lu,Lv):
    a,b,c=nat('R'+str(case)+'a'),nat('R'+str(case)+'b'),nat('C'+str(case))
    assert a*b==c and gcd(c,210)==1
    ft=hashlib.sha256();rct=0
    for r in range(210):
        if gcd(r,210)>1:continue
        for l,h in [(0,8192),(8192,10240)]:
            z=1
            for k in range(l,h):
                z=z*(210*k+r)%c
            assert gcd(c,z)==1
            ft.update(json.dumps([r,l,h,str(z)],separators=(',',':')).encode()+b'\n')
            rct+=1
    f,g=fib(n)
    assert f==prod(Lu)*a and g==prod(Lv)*b
    assert [p for p in ps if f%p==0]==Lu and [p for p in ps if g%p==0]==Lv
    cap,d=149,2
    assert (B+1)**(cap+1)>max(f,g)
    X,Y=f*prod(p-1 for p in Lu)*prod(Lv),g*prod(p-1 for p in Lv)*prod(Lu)
    M,N=(B+d*cap)*X**d,B*Y**d
    assert M<N
    return dict(n=n,prime_count=len(ps),wheel_products=rct,wheel_residue_sha=ft.hexdigest(),lower_mask=Lu,upper_mask=Lv,positive_integer_gap_bitlen=(N-M).bit_length(),cofactor_bits=c.bit_length())
print(json.dumps([calc(0,3031,[13],[3,7,757,4547]),calc(1,3703,[13,8693,28657],[3,7,2777])],sort_keys=True))
