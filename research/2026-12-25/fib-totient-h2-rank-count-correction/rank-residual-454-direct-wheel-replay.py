import hashlib,json,os,resource,sys,time
from collections import Counter
from functools import lru_cache
from math import gcd,isqrt,lcm,prod
from pathlib import Path

# Bounded replay; no sieve table, enumeration of prime candidates, network or probabilistic decisions.
os.nice(19)
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(130*1024**2,130*1024**2))
resource.setrlimit(resource.RLIMIT_CPU,(55,55))
base=1001
W=2*3*5*7*11*13
Q=lcm(*range(1,base+1))
assert Q%W==0 and all(Q%j==0 for j in range(1,base+1))
read=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(read).hexdigest()=='619e799220cf6d1736444c5ff5405f37d7df9502ff11f7c93202c822e5244bf8'
rows=json.loads(read)
assert len(rows)==454 and len({a[0] for a in rows})==454
start=time.monotonic()

@lru_cache(maxsize=2048)
def fib(n):
    if n==0:return (0,1)
    a,b=fib(n//2);c=a*(2*b-a);d=a*a+b*b
    return (d,c+d) if n%2 else (c,d)

@lru_cache(maxsize=2048)
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def dv(m):
    return {u for d in range(1,179) if d*d<=m and m%d==0 for u in (d,m//d)}

def before(a,s,x):
    return 0 if x<a else 1+(x-a)//s

def certificate(C,B,m,r,side):
    assert m%2==0 or r%2==1
    s=(4 if m%2 else (2 if r%2 else 1))*r
    a=1 if side==0 else ((2*r if m%2 else s)-1)
    lo,hi=before(a,s,base),before(a,s,B)
    assert lo<=hi and (s*hi+a)>B and (s*lo+a)>base
    if hi>0:assert s*(hi-1)+a<=B
    if lo>0:assert s*(lo-1)+a<=base
    count=hi-lo; k=max(1,count.bit_length())
    assert count<2**k
    # Multiplying residues chunkwise gives the same gcd as the full balanced wheel product.
    h=1;buf=[];used=0
    for j in range(lo,hi):
        p=a+s*j
        assert base<p<=B
        if gcd(p,W)==1:
            used+=1;buf.append(p)
        if len(buf)==128:
            h=h*prod(buf)%C;buf.clear()
    h=h*prod(buf)%C
    return count,used,gcd(h,C),k

H=hashlib.sha256();C0=Counter();maxW=(0,0,0);tiny=Counter()
for n,B,m,L,U,expected in rows:
    assert 4501<=n<=31504 and m in (n,n+1) and B>base and B%4==1
    u=2*n+1-m
    assert 0<m<179**2 and 0<u<179**2
    f,g=fib(m)[0],fib(u)[0]
    assert len(set(L))==len(L) and len(set(U))==len(U)
    assert all(prime(p) and p<=B and f%p==0 for p in L)
    assert all(prime(p) and p<=B and g%p==0 for p in U)
    co=f
    for p in L:
        while co%p==0:co//=p
    assert co>0 and gcd(co,Q)==1
    candidates=sorted(q for q in dv(m) if gcd(co,fib(q)[0])>1)
    mins=[r for r in candidates if all(r%q for q in candidates if q<r)]
    assert expected==mins,(n,expected,mins)
    npos=nkept=0
    for r in mins:
        for side in (0,1):
            cnt,kept,gc,k=certificate(co,B,m,r,side)
            assert gc==1,(n,B,m,r,side,gc)
            npos+=cnt;nkept+=kept
            H.update(json.dumps([n,B,r,side,cnt,kept,gc,k],separators=(',',':')).encode()+b'\n')
    lowNum,upNum=prod(p-1 for p in L),prod(p-1 for p in U)
    if m==n+1:A,D=1618033*lowNum*prod(U),10**6*upNum*prod(L)
    else:A,D=10**6*lowNum*prod(U),1618034*upNum*prod(L)
    bits=((B+1)**100).bit_length()-1
    assert 2**bits <= (B+1)**100 < 2**(bits+1)
    c=100*(7*m//10)//bits
    assert f<(B+1)**(c+1)
    dd=4 if m%2 else 2
    assert B*A**dd>(B+dd*c)*D**dd
    C0.update(rows=1,cofactor_gcd=1,classes=len(mins),wheel_checks=2*len(mins),
              raw_AP_positions=npos,wheel_retained_positions=nkept,low_prime_incidences=len(L),upper_prime_incidences=len(U))
    maxW=max(maxW,(nkept,n,B));tiny[B]+=1
assert C0['raw_AP_positions']==911385 and C0['classes']==1165 and C0['wheel_checks']==2330
print(json.dumps(dict(cutoff=base,wheel=W,counts=C0,heaviest=maxW,bins=sorted(tiny.items()),
    exact_digest=H.hexdigest(),elapsed=round(time.monotonic()-start,3)),sort_keys=True))
