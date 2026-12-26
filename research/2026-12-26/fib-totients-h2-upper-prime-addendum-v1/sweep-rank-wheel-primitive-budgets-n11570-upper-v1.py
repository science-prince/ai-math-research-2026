from collections import Counter
from fractions import Fraction
from hashlib import sha256
from heapq import heapify, heappop, heappush
from math import gcd, isqrt, prod, lcm
from pathlib import Path
import json, os, resource, time

os.nice(19)
os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(120*2**20,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(22,22))
P=Path(__file__).resolve().parent
route=(P/'h2-route-4501-31504-v1.bin').read_bytes()
assert len(route)==27004 and sha256(route).hexdigest()=='276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4'

# Every F_r for r in this established list has only prime factors <=1001.
smooth={1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21,22,24,26,27,28,30,36,42,44,88}
small=[x for x in range(2,1002) if all(x%a for a in range(2,isqrt(x)+1))]
assert len(small)==168
wheelLimit=1001
wheelFactors=[p for p in small if p<=wheelLimit]
wheel=prod(wheelFactors)
assert 0<wheel and all(1<p<=1001 for p in wheelFactors)
fib=[0,1]
while len(fib)<=31505:fib.append(fib[-1]+fib[-2])
for d in sorted(smooth):
    t=fib[d]
    for a in small:
        while t%a==0:t//=a
    assert t==1

def divisors(m):
    d=set()
    for a in range(1,isqrt(m)+1):
        if m%a==0:d.update((a,m//a))
    return sorted(d)

def front_ratio(n,m):
    o=n if m==n+1 else n+1
    hi,lo=(1000000,1618033) if m==n+1 else (1618034,1000000)
    # Independent direct verification of the same rational Fibonacci ratio bound.
    assert lo*fib[o]<=hi*fib[m]
    L=[p for p in small if fib[m]%p==0]
    U=[p for p in small if fib[o]%p==0]
    return hi*prod(p-1 for p in U)*prod(L),lo*prod(p-1 for p in L)*prod(U)


from functools import lru_cache
sample=(P/'sweep-rank-wheel-polarity-v1.actual.json').read_bytes()
assert sha256(sample).hexdigest()=='054ca1c5bfc7162764dcc330a0d9ac109f6052cfe459636e3c0efa785e8b3456'
baseline={k:{r['n'] for r in v['items']} for k,v in json.loads(sample)['grid']['raw'].items()}
at=(0,8,16,32,64,128,256)
focus={11570}
T=(P/'h2-adaptive-minimum-cutoff-exact.table.json').read_bytes()
assert sha256(T).hexdigest()=='e968dd4151ce69a0480a7fd4c69d2f7e5c6136473b8e3a5f957d77747f028e37'
upperTable={q[0]:q for q in json.loads(T)}
@lru_cache(None)
def exactOldUpper(n,m):
    no=n+1 if m==n else n
    lower=[p for p in small if fib[m]%p==0]
    up={p for p in small if fib[no]%p==0}
    old=upperTable[n]
    if old[2]==m:
        assert all(p>1 and all(p%d for d in range(2,isqrt(p)+1)) and fib[no]%p==0 for p in old[4])
        up.update(old[4])
    if m==n+1:
        bound=2000001
        sieve=bytearray(b'\1')*(bound+1)
        sieve[:2]=bytes(2)
        for p in range(2,isqrt(bound)+1):
            if sieve[p]:sieve[p*p::p]=bytes((bound-p*p)//p+1)
        up.update(p for p in range(1002,bound+1) if sieve[p] and fib[no]%p==0)
    hi,lo=(1000000,1618033) if m==n+1 else (1618034,1000000)
    assert lo*fib[no]<=hi*fib[m]
    return hi*prod(p-1 for p in up)*prod(lower),lo*prod(p-1 for p in lower)*prod(up),sorted(p for p in up if p>1001)

@lru_cache(None)
def primitiveBudget(r):
    d=divisors(r)
    lam=lcm(*(fib[t] for t in d if t!=r))
    fr=fib[r]
    assert fr%lam==0
    c=fr//lam
    for p in small:
        while c%p==0:
            assert c>0
            c//=p
    assert c>=1 and fr%(c*lam)==0
    return c

def oneRankCandidates(r):
    # A true prime of exact rank r divides F(r) itself. In particular its
    # mod-4 parity can be inferred at r, not only at the multiple m.
    step=(4 if r%2 else 1)*r
    aa=(1,2*r-1 if r%2 else step-1)
    st=[]
    for i,a in enumerate(aa):
        q=a+step*max(0,(1001-a)//step+1)
        st.append((q,i))
    heapify(st)
    old=0
    while True:
        q,i=heappop(st)
        heappush(st,(q+step,i))
        if q>old and q%5 in ((1,4) if i==0 else (2,3)) and gcd(q,wheel)==1:
            old=q
            yield q
@lru_cache(None)
def rankStats(r):
    budget=primitiveBudget(r)
    out={k:dict(N=1,D=1,count=0) for k in at}
    if budget<1002:
        return out
    for j,q in enumerate(oneRankCandidates(r),1):
        rem=fib[r]%q if j<=max(at) else None
        for k,t in out.items():
            if 'frontier' in t or (j<=k and rem!=0):continue
            if t['D']*q>budget:
                t['frontier']=q
            else:
                t['N']*=q-1;t['D']*=q;t['count']+=1
        if all('frontier' in t for t in out.values()):break
    return out
def shaN(k):
    return sha256(k.to_bytes(max(1,(k.bit_length()+7)//8),'big')).hexdigest()
R={k:{} for k in at}
t0=time.monotonic()
for n,v in enumerate(route,4501):
    if n not in focus:continue
    assert v==255
    for m in (n,n+1):
        h,a,Uext=exactOldUpper(n,m)
        if h>=a:continue
        rs=divisors(m)
        rr={r:rankStats(r) for r in rs if primitiveBudget(r)>=1002}
        for k,D in R.items():
            if n in D:continue
            gain=prod(z[k]['N'] for z in rr.values());cost=prod(z[k]['D'] for z in rr.values());delta=gain*a-h*cost
            if delta<=0:continue
            D[n]=dict(n=n,m=m,route=v,supplementalUpperPrimes=Uext,minimumCrossMarginSHA=shaN(delta),
                   normalizedGapApprox=float(Fraction(delta,cost*a)),
                   perRankCounts={r:z[k]['count'] for r,z in rr.items()},productBitCounts=[gain.bit_length(),cost.bit_length()])
    for k,l in zip(at,at[1:]):
        assert n not in R[k] or n in R[l]
summary={}
for k,rs in R.items():
    ss=set(rs); old=baseline[str(min(k,64))]&focus
    new=ss-old
    summary[k]=dict(groupPass=len(rs),groupTrueResidual=sum(x['route']==255 for x in rs.values()),
        previousPass=len(old),combinedPass=len(ss|old),newRelativeToPrevious=sorted(new),newBeyondPreviousMax64=sorted(ss-baseline['64']),
        newRelativeTrueResidual=sum(rs[n]['route']==255 for n in new),rows=list(rs.values()))
print(json.dumps(dict(scope='Targeted six-case exact follow-on retaining independently verified old upper-side prime factors. No new Lean checks or stock verdict.',
    testedRows=len(focus),targeted=sorted(focus),seconds=round(time.monotonic()-t0,6),distinctRankBudgets=primitiveBudget.cache_info().currsize,
    distinctEvaluatedCandidateRanks=rankStats.cache_info().currsize,summary=summary),indent=2,sort_keys=True))
