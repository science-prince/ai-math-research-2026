"""Bounded original Fibonacci-totient comparison route for n divisible by 3.
No per-index tests F_n mod p: only fixed small Fibonacci support, ordinary
rank congruences and exact primitive rank quotients. Arithmetic, not Lean.
"""
from pathlib import Path
from hashlib import sha256
from functools import lru_cache
from fractions import Fraction
from math import isqrt,gcd,lcm
from argparse import ArgumentParser
import json,struct
D=Path(__file__).resolve().parent
R=32; GRID=1<<40; LO=4503; HI=31503
@lru_cache(None)
def fib(n):
    if not n:return (0,1)
    a,b=fib(n//2);c=a*(2*b-a);d=a*a+b*b
    return (d,c+d) if n%2 else (c,d)
RLOW=Fraction(1618033,1000000);RHIGH=Fraction(1618035,1000000)
# The recurrence on Fibonacci ratios is decreasing on the positive reals.
assert RLOW <= Fraction(fib(17)[1],fib(17)[0]) <= RHIGH
assert RLOW <= 1+1/RHIGH and 1+1/RLOW <= RHIGH

def small_exact_support(m):
    original=m;p=2;a=[]
    while p*p<=m:
        if m%p==0:
            v=0
            while m%p==0:m//=p;v+=1
            assert all(p%q for q in range(2,isqrt(p)+1));a.append((p,v))
        p+=1
    if m>1:
        assert all(m%q for q in range(2,isqrt(m)+1));a.append((m,1))
    value=1
    for p,v in a:value*=p**v
    assert value==original
    return a
small_table={r:small_exact_support(fib(r)[0]) for r in range(1,R+1)}
small_primes={p for ps in small_table.values() for p,v in ps}
small_ranks={p:min(r for r in range(1,R+1) if any(z==p for z,e in small_table[r])) for p in small_primes}
assert {p for p in (2,3,5,7,11,13)}<=small_primes
for p,r in small_ranks.items():
    assert fib(r)[0]%p==0 and all(fib(k)[0]%p for k in range(1,r))

spf=list(range(HI+2))
for p in range(2,isqrt(HI+1)+1):
    if spf[p]==p:
        for k in range(p*p,HI+2,p):
            if spf[k]==k:spf[k]=p

def index_factors(r):
    while r>1:
        p=spf[r];assert p>=2 and r%p==0
        yield p
        while r%p==0:r//=p

def divisors(n):
    a=[];b=[]
    for d in range(1,isqrt(n)+1):
        if n%d==0:
            a.append(d)
            if d*d!=n:b.append(n//d)
    return a+b[::-1]
stat=dict(usedDistinctRanks=0,admittedRawPrefixCandidates=0,inspectedProgressionSlots=0,nontrivialRankBudgets=0)
@lru_cache(None)
def group_lower(r):
    assert r>R
    f=fib(r)[0]; base=lcm(*(fib(r//q)[0] for q in index_factors(r)))
    b,rem=divmod(f,base);assert rem==0 and b>=1
    stat['usedDistinctRanks']+=1;stat['nontrivialRankBudgets']+=int(b>1)
    w=GRID;pref=1;k=1;step=(2 if r%2 else 1)*r
    # These are sorted possible primes, but we do not assume any candidate prime.
    while True:
        for p,chi in ((k*step-1,-1),(k*step+1,1)):
            stat['inspectedProgressionSlots']+=1
            if p>b:return w
            if p in small_primes or gcd(p,30030)>1 or (1 if p%5 in (1,4) else -1)!=chi:continue
            v=pref*p
            if v>b:return w
            pref=v;w=w*(p-1)//p;stat['admittedRawPrefixCandidates']+=1
        k+=1

def certified_grid(n):
    m=n+1; ds=divisors(m); w=GRID
    for p,r in sorted(small_ranks.items()):
        if m%r==0:w=w*(p-1)//p
    for r in ds:
        if r>R:w=w*group_lower(r)//GRID
    return w

ap=ArgumentParser();ap.add_argument('mode',choices=('sample','all','compare'));ap.add_argument('--no-save',action='store_true');a=ap.parse_args()
ns=range(LO,HI+1,213 if a.mode=='sample' else 3)
rows=[]; low=[]; fail=[]
for n in ns:
    w=certified_grid(n); gap=w*1618033-500000*GRID
    rows.append((n,w,gap));low.append((w,n))
    if gap<=0:fail.append([n,w,gap])
result=dict(scope='Arithmetic rank-budget lower bound only, no Lean or official hosted result.',mode='sample' if a.mode=='sample' else 'full',
   nRange=[LO,HI],nStep=ns.step,grid=GRID,rankExactCutoff=R,sampleCount=len(rows),positiveCount=len(rows)-len(fail),insufficient=fail,
   smallestTenGridWeights=sorted(low)[:10],smallRanks=small_ranks,ratioLower=[RLOW.numerator,RLOW.denominator],ratioUpper=[RHIGH.numerator,RHIGH.denominator],
   formula='Phi(F[n+1])/F[n+1] >= gridweight/grid. Phi(F[n]) <= F[n]/2. Compare 1618033*gridweight with 500000*grid.',
   work=stat,compactRowsSHA256=sha256(b''.join(struct.pack('<IQq',n,w,g) for n,w,g in rows)).hexdigest(),
   minimumCrossMarginGridNumerator=min(g for n,w,g in rows))
ed=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode(); dest=D/('SAMPLE.actual.json' if a.mode=='sample' else 'ALL.actual.json')
if a.mode=='compare':assert dest.read_bytes()==ed
elif not a.no_save:dest.open('xb').write(ed)
print(len(rows)-len(fail),len(rows),'positive', 'insufficient',fail[:12], 'smallest',sorted(low)[:3],stat,'result SHA',sha256(ed).hexdigest(),flush=True)
