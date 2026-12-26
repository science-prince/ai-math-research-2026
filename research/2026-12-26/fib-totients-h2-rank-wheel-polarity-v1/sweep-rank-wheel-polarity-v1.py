from collections import Counter
from fractions import Fraction
from hashlib import sha256
from heapq import heapify, heappop, heappush
from math import gcd, isqrt, prod
from pathlib import Path
import json, os, resource, time

os.nice(19)
os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(120*2**20,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(19,19))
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

def candidates(m):
    # Any distinct prime >1001 of F_m lies in this union by its rank r | m,
    # the two established AP anchors, and the small-prime exclusion wheel.
    h=[]
    for r in divisors(m):
        if r in smooth:continue
        s=(4 if m%2 else (2 if r%2 else 1))*r
        for plus,a in enumerate((2*r-1 if m%2 else s-1,1)):
            q=a+s*max(0,(1001-a)//s+1)
            assert q>1001
            h.append((q,s,plus))
    assert h
    heapify(h)
    last=0
    while True:
        q,s,plus=heappop(h)
        heappush(h,(q+s,s,plus))
        # Euler's criterion + quadratic reciprocity at 5 select the exact sign
        # for primes. Composite candidates may also be admitted conservatively.
        if q>last and q%5 in ((1,4) if plus else (2,3)) and gcd(q,wheel)==1:
            last=q
            yield q

def digest_nat(n):
    return sha256(n.to_bytes(max(1,(n.bit_length()+7)//8),'big')).hexdigest()


GRID=(0,8,16,32,64)
v2=(P/'sweep-rank-wheel-min-product-extended-1001-v2.actual.json').read_bytes()
v2_pin=[ln.split()[0] for ln in (P/'H2-RANK-WHEEL-MIN-PRODUCT-EXTENDED-V2-PAPER.sha256').read_text().splitlines() if ln.split()[-1]=='sweep-rank-wheel-min-product-extended-1001-v2.actual.json']
assert v2_pin==[sha256(v2).hexdigest()]
old_v2={z['n'] for z in json.loads(v2)['rows']}
def proof_tests(m,n,mode):
    H,A=front_ratio(n,m)
    if H>=A:return []
    C=100*((7*m)//10)//996
    cap_raw=1<<((7*m)//10)
    Fs=fib[m]
    L=[p for p in small if Fs%p==0]
    known=prod(L)
    assert Fs%known==0
    budget=(cap_raw-1)//known if mode=='small-front' else cap_raw-1
    assert Fs<cap_raw and Fs//(known if mode=='small-front' else 1)<=budget and Fs<1002**(C+1)
    st={k:dict(d=1,u=1,n=0) for k in GRID}
    tests=[]
    for ix,q in enumerate(candidates(m),1):
        x=Fs%q if ix<=max(GRID) else None
        if x is not None:
            tests.append((q,x))
        for k,t in st.items():
            if 'boundary' in t:continue
            if ix<=k and x!=0:continue
            if t['n']==C or t['d']*q>budget:
                t['boundary']=q
                t['budgetBoundary']=t['d']*q>budget
            else:
                t['d']*=q
                t['u']*=q-1
                t['n']+=1
        if all('boundary' in t for t in st.values()):break
    out=[]
    for k,t in st.items():
        delta=t['u']*A-t['d']*H
        if delta<=0:continue
        out.append((k,dict(m=m,possibleTailSize=t['n'],boundary=t['boundary'],removedAmongEarly=sum(rem!=0 for _,rem in tests[:k]), tested=len(tests[:k]),
             frontSquarefreeProduct=known,budgetBoundary=t['budgetBoundary'],minimumCrossMarginSHA=digest_nat(delta),
             testedPrefixAndResidueSHA=sha256(json.dumps(tests[:k],separators=(',',':')).encode()).hexdigest(),
             normalizedGapApprox=float(Fraction(delta,t['d']*A)))))
    return out
t0=time.monotonic()
items={mode:{k:{} for k in GRID} for mode in ('raw','small-front')}
for n,r in enumerate(route,4501):
    if r<66:continue
    for mode,W in items.items():
        for m in (n,n+1):
            for k,t in proof_tests(m,n,mode):
                if n not in W[k]:
                    W[k][n]=dict(n=n,route=r,**t)
        for a,b in zip(GRID,GRID[1:]):
            assert n not in W[a] or n in W[b]
    assert all(n not in items['raw'][k] or n in items['small-front'][k] for k in GRID)
prior=(P/'sweep-rank-wheel-adaptive-prefix-v1.actual.json').read_bytes()
assert sha256(prior).hexdigest()=='22a4edb9f8408b29a7a0c2289f8d79b1afc41c691fcf27007798d6dc3f166395'
prior=json.loads(prior)
assert old_v2=={r['n'] for r in prior['grid']['raw']['0']['items']}
base={}
for mode,results in items.items():
    base[mode]={}
    for k,qs in results.items():
        old={q['n'] for q in prior['grid'][mode][str(k)]['items']}
        assert old<=set(qs)
        base[mode][k]=dict(old=len(old),new=len(qs),newlyWinning=sorted(set(qs)-old))
smallPrimeChecks=0
for p in range(7,10001):
    if any(p%d==0 for d in range(2,isqrt(p)+1)):continue
    t=p-1 if p%5 in (1,4) else p+1
    assert fib[t]%p==0,(p,t)
    smallPrimeChecks+=1
assert smallPrimeChecks==1226
facts={}
for mode,sets in items.items():
    facts[mode]={}
    for k,rs in sets.items():
        facts[mode][k]=dict(success=len(rs),residual=sum(r['route']==255 for r in rs.values()),
                            newAgainstWheel1001=sorted(set(rs)-old_v2),
                            currentV33Markers=sorted(set(rs)&{17569,17645,17744,17919}),
                            nextV34Markers=sorted(set(rs)&{17989,18151,18290,18326,18332,18409,18425}),
                            items=list(rs.values()))
print(json.dumps(dict(scope='Exact arithmetic only, no Lean or official verdict.',testedRows=sum(x>=66 for x in route),
                      routeSHA256=sha256(route).hexdigest(),v2SHA256=sha256(v2).hexdigest(),seconds=round(time.monotonic()-t0,5),
                      grid=facts,polarityComparison=base,exactFibonacciNeighborSanityChecks=smallPrimeChecks),indent=2,sort_keys=True))
