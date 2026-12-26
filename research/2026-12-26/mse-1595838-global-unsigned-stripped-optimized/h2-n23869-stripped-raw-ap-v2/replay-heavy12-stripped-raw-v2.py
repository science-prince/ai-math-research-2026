"""Exact check of the prescribed 12 ordinary Fibonacci comparison certificates."""
import json,resource,os
from hashlib import sha256
from math import gcd,isqrt,lcm,prod
from fractions import Fraction
from pathlib import Path
resource.setrlimit(resource.RLIMIT_AS,(180*2**20,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(8,8))
os.nice(19); os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
D=Path(__file__).resolve().parent.parent
h=lambda b:sha256(b).hexdigest()
def read(p,w):
    b=p.read_bytes(); assert not p.is_symlink() and h(b)==w
    return json.loads(b)
R='e0316982b481c0f69f25bca2cafab3e4a15753dacd43a2a52b0346c1c862a2f8'
S='b51edd70c97a54e8b6635c1d50ae39d4c2a29a884927cce409c8ae90f06ac0ad'
dr=read(D/'sweep-primitive-heavy12-even-rank-v1.actual.json',R)['rows']
ds=read(D/'h2-n23869-global-unsigned-v1/HEAVY12-GLOBAL-UNSIGNED-GCD.actual.json',S)['runs']
old={z['n']:z for z in ds}
def fib(n):
    if n==0:return 0,1
    x,y=fib(n//2);a,b=x*(2*y-x),x*x+y*y
    return (a,b) if n%2==0 else (b,a+b)
def d0(r):return sorted({k for j in range(1,isqrt(r)+1) if r%j==0 for k in (j,r//j) if k<r})
def shN(n):return h(n.to_bytes(max(1,(n.bit_length()+7)//8),'big'))
def prime(n):return n>1 and all(n%d for d in range(2,isqrt(n)+1))
rows=[]
for x in dr:
    n,m,o=x['n'],x['lowerIndex'],x['upperIndex']; f,g=fib(m)[0],fib(o)[0]; older=old[n]
    oldL=x['exactKnownLower']; L=sorted(set(oldL)|set(older['newVerifiedSupport'])); U=x['exactKnownUpper']
    assert all(prime(q) and f%q==0 for q in L) and all(prime(q) and g%q==0 for q in U)
    Q=f; E=[]
    for q in L:
        v=0
        while Q%q==0:Q//=q;v+=1
        assert v
        E.append([q,v])
    assert Q*prod(q**v for q,v in E)==f
    B=x['alternative']['refined']['rankEvidence']; comb=1; count=0; S0=set(); A=Fraction(1); k0=0
    for i,y in B.items():
        r=int(i); C=y['candidateBoundary']
        assert 1002<C
        P=[a+r*j for a in (1,r-1) for j in range(C//r+1)]
        S0.update(P); count+=len(P); comb*=prod(P)
        bb=fib(r)[0]//lcm(*(fib(j)[0] for j in d0(r)))
        for q in oldL:
            while bb%q==0:bb//=q
        assert shN(bb)==y['primitiveBudgetSHA256']
        k=0;z=1
        while z*C<=bb:z*=C;k+=1
        assert C**k<=bb<C**(k+1)
        A*=Fraction(C-1,C)**k;k0+=k
    assert gcd(Q,comb)==1
    a,b=(1000000,1618033) if m==n+1 else (1618034,1000000)
    assert a*f>=b*g
    threshold=Fraction(a,b)*prod(Fraction(p-1,p) for p in U)
    lo=A*prod(Fraction(p-1,p) for p in L)
    gap=lo/threshold-1
    assert gap>0 and [shN(gap.numerator),shN(gap.denominator)]==older['exactRelativeGapSHA256']
    rows.append(dict(n=n,rawExpandedEntries=count,uniqueExpandedEntries=len(S0),wholeProductBits=comb.bit_length(),wholeProductSHA256=shN(comb),
       strippedQuotientSHA256=shN(Q),strippedQuotientBits=Q.bit_length(),sourceKnownPowers=E,
       exactSamePositiveGap=True,exactCoprime=1,rankCardinalityCaps=k0,relativeGapApprox=float(gap)))
assert len(rows)==12
print(json.dumps(dict(scope='Fixed 12 exact numeric replays, not Lean- or stock-verified.',
    refinedInputSHA=R,filteredInputSHA=S,exactPositive=len(rows),additionalFactorsRequired=0,
    totalRawEntries=sum(x['rawExpandedEntries'] for x in rows),rows=rows),sort_keys=True,indent=2))
