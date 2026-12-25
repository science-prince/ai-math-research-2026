"""Exact offline rank-stratum Euler certificates; no factoring of large Fibonacci numbers."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import gcd,isqrt,lcm,prod
from pathlib import Path
import json,os,re,resource,sys
os.nice(19)
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(100*1024**2,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(5,5))
sys.set_int_max_str_digits(0)
root=Path(__file__).resolve().parent
def load(n,s):
    b=(root/n).read_bytes()
    assert sha256(b).hexdigest()==s,n
    return b
def arrange(x):
    return json.dumps(x,sort_keys=True,separators=(',',':')).encode()
src=load('h2-next512-production-v39.verified.lean','97ea174196d5a5e5206e1d1ae85f7a61959491e593b9e90cdbda2f6b03642155').decode()
front=[]
for k in range(14):
    a=src.index(f'private def rankPart{k} : List PrimeRankEntry := [')
    b=src.index(f'private theorem rankPart{k}_ok',a)
    front.extend((int(p),int(r)) for p,r in re.findall(r'⟨(\d+),\s*\d+,\s*(\d+),\s*\[',src[a:b]))
assert len(front)==168
support={}
for p,r in front:
    support[r]=support.get(r,1)*p
route=load('h2-route-4501-31504-v1.bin','276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4')
target=[(n,m) for n,B,m,L,U,M in json.loads(load('rank-residual-upper-trim.table.json','9637326dd1a1a65f638c4c71cf796eee3069718990a9ae2da82d9d5cbbdfba18')) if route[n-4501]==255]
assert len(target)==263 and len(set(n for n,_ in target))==263
@lru_cache(maxsize=3072)
def F(n):
    if n==0: return 0,1
    a,b=F(n//2)
    c=a*((b<<1)-a);d=a*a+b*b
    return (d,c+d) if n%2 else (c,d)
def divisors(m):
    ds=[d for d in range(1,isqrt(m)+1) if m%d==0]; return ds+[m//d for d in reversed(ds) if m//d!=d]
def small_primes(m):
    ps=[]; x=m
    for p in range(2,isqrt(m)+1):
        if x<p*p: break
        if x%p==0:
            ps.append(p)
            while x%p==0: x//=p
    if x>1:ps.append(x)
    return ps
def cap_for_rank(r,mode):
    s=prod(p for p,a in front if r%a==0)
    if mode=='exp':
        return (1<<(7*r//10))//s
    if mode=='sub':
        d=r//small_primes(r)[0] if r>1 else 1
        lb=2*((d-5)//3)+2 if d>=5 else 0
        return (1<<max(0,7*r//10-lb))//s
    f=F(r)[0]
    div=lcm(*(F(r//p)[0] for p in small_primes(r)))
    assert f%(s*div)==0,(r,mode)
    return f//(s*div)
@lru_cache(maxsize=512)
def rec(r,mode):
    B=1001; cap=cap_for_rank(r,mode)
    N=D=1; steps=0; k=max(1,(B-1)//lcm(2,r)); M=lcm(2,r)
    # M=2 only for ranks 1,2 whose caps are far below B+1.
    if cap<=B:return N,D,steps,0
    assert M>=4
    while True:
        for p in (M*k-1,M*k+1):
            if p<=B or gcd(p,30030)!=1:continue
            sign=1 if p%5 in (1,4) else -1
            if (p-sign)%r:continue
            if (((p-sign)//2)%r==0)!=(p%4==1):continue
            if D*p>cap:return N,D,steps,p
            D*=p;N*=p-1;steps+=1
        k+=1
def front_ratio(m):
    t=[p for p,r in front if m%r==0]
    return prod(p-1 for p in t),prod(t),t

mode=sys.argv[1]
assert mode=='exp'
data=[];marks=Counter();worst=[]
for n,m in target:
    assert m in (n,n+1)
    N,D,L=front_ratio(m); U,V,S=front_ratio(2*n+1-m)
    count=0; traces=[]
    for r in divisors(m):
        a,b,c,p=rec(r,mode);N*=a;D*=b;count+=c
        if p:traces.append([r,c,p])
    a,b=(1618033,10**6) if m==n+1 else (10**6,1618034)
    left,right=a*N*V,b*U*D
    passed=left>right
    marks['branches']+=len(traces)
    marks['candidate_points']+=count
    marks['passes']+=passed
    if passed:
        f=F(m)[0];g=F(2*n+1-m)[0]
        assert N*f*V>U*g*D
        marks['byActualFib']+=1
    data.append([n,m,passed,count,traces,sha256(arrange([str(left),str(right)])).hexdigest()])
enc=arrange(data)
output={'mode':mode,'scope':'rank-stratified signed Frobenius plus 2-adic full small-front exponential capacity exact offline Euler lower-bound experiment for the 263 cutoff-routed H2 rows; not Lean','counts':marks,'originalRows':len(data),'passed':[n for n,m,b,k,t,s in data if b],'tableSHA':sha256(enc).hexdigest()}
p=root/f'rank-stratified-signed-fullsmallfront-{mode}-v1.table.json'
if p.exists():assert p.read_bytes()==enc
else:
    with p.open('xb') as f: f.write(enc)
print(json.dumps(output,sort_keys=True))
