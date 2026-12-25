"""Exact unsigned sorted-prime-envelope screen of the 454 previously checked hard rows."""
from hashlib import sha256
from math import gcd,isqrt,lcm,prod
from pathlib import Path
from functools import lru_cache
import json,os,resource,sys
os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(95*2**20,)*2);resource.setrlimit(resource.RLIMIT_CPU,(5,5))
sys.set_int_max_str_digits(0)
p=Path(__file__).resolve().parent
pin='e968dd4151ce69a0480a7fd4c69d2f7e5c6136473b8e3a5f957d77747f028e37'
source=(p/'h2-adaptive-minimum-cutoff-exact.table.json').read_bytes();assert sha256(source).hexdigest()==pin
T=json.loads(source);assert len(T)==454
route=(p/'h2-route-4501-31504-v1.bin').read_bytes();assert sha256(route).hexdigest()=='276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4'

@lru_cache(maxsize=4096)
def fib(n):
    if not n:return 0,1
    a,b=fib(n//2);c,d=a*(2*b-a),a*a+b*b
    return (d,c+d) if n%2 else (c,d)

@lru_cache(maxsize=4096)
def divisors(n):
    return tuple(sorted({q for d in range(1,isqrt(n)+1) if n%d==0 for q in (d,n//d)}))

@lru_cache(maxsize=4096)
def is_small_prime(x):
    return 2<=x<=10**10 and all(x%d for d in range(2,isqrt(x)+1))

def budget(G,r,B):
    if is_small_prime(G):
        assert G>B
        return G-1,G,0,G
    if G<=B:return 1,1,0,0
    assert r>=3
    step=lcm(2,r);j=max(1,(B-1)//step)
    X,Y,vis=1,1,0
    # No signed or mod-4 filter in this stream, even for odd m.
    while True:
        for q in (step*j-1,step*j+1):
            if q<=B or gcd(q,30030)!=1:continue
            vis+=1
            if Y*q>G:return X,Y,vis,q
            X*=q-1;Y*=q
        j+=1

def proxy(row,B):
    _,_,m,_,_,rs=row
    return sum(2*(B//((4 if m%2 else (2 if r%2 else 1))*r)+1) for r in rs)

out=[]
for row in T:
    n,old,m,L,U,rs=row;h=2*n+1-m
    assert m in (n,n+1) and L==sorted(set(L)) and U==sorted(set(U))
    fc=fib(m)[0];gc=fib(h)[0];C=fc
    for q in L:
        assert is_small_prime(q) and fc%q==0
        count=0
        while C%q==0:C//=q;count+=1
        assert 1<=count<=64
    for q in U:assert is_small_prime(q) and gc%q==0
    factors=[]
    for r in divisors(m):
        f=fib(r)[0];D=lcm(*(fib(s)[0] for s in divisors(r) if s<r));assert f%D==0
        G=gcd(C,f//D)
        if G>1:factors.append((r,G))
    fn,fd=prod(q-1 for q in L),prod(L);gn,gd=prod(q-1 for q in U),prod(U)
    a,b=(1618033,10**6) if m==n+1 else (10**6,1618034)
    assert a*gc<=b*fc
    values=sorted({z for z in [*(1000*(2**j)+1 for j in range(11)),old] if z<=old})
    for B in values:
        nA,dA=fn,fd;vis=0;trace=[]
        for r,G in factors:
            X,Y,v,q=budget(G,r,B);nA*=X;dA*=Y;vis+=v
            trace.append((r,G.bit_length(),v,q))
        if a*nA*gd>b*gn*dA:
            assert fc*nA*gd>gc*gn*dA
            sha=sha256(str(a*nA*gd-b*gn*dA).encode()).hexdigest()
            out.append([n,old,B,proxy(row,old),proxy(row,B),vis,route[n-4501],sha,trace]);break
    else:out.append([n,old,None,proxy(row,old),None,None,route[n-4501],None,[]])
checked=[r for r in out if r[2] is not None];reduced=[r for r in checked if r[2]<r[1]]
ranked=sorted(out,key=lambda r:(-r[3],r[0]))[:40];z=[r for r in reduced if r[6]==255]
full=sorted([n for n,old,c,*_ in checked if c==1001])
res={'scope':'exact unsigned ratio screen with smaller cutoff; absence below proposed cutoff follows from earlier exact cutoff input, not independently replayed here; no Lean/official/runtime claim',
    'inputSHA256':pin,'rows':len(out),'positive':len(checked),'strictCutoffReductions':len(reduced),
    'positiveAt1001':len(full),'strictOriginalHighCutoffReductions':len(z),'originalHighCutoffPositiveAt1001':sum(r[6]==255 for r in checked if r[2]==1001),
    'reducedOldAPProxy':sum(r[3] for r in reduced),'reducedNewAPProxy':sum(r[4] for r in reduced),'reducedUnsignedStreamVisits':sum(r[5] for r in reduced),
    'top40AllReduced':all(r[2] is not None and r[2]<r[1] for r in ranked),
    'top40OldAPProxy':sum(r[3] for r in ranked),'top40NewAPProxy':sum(r[4] for r in ranked if r[2] is not None),
    'top40UnsignedStreamVisits':sum(r[5] for r in ranked if r[2] is not None),
    'table':out}
print(json.dumps(res,sort_keys=True,separators=(',',':')))
