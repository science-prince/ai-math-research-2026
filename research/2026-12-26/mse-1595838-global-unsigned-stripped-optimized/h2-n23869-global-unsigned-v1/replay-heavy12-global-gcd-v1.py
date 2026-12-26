"""Reproduce the fixed 12-row strictly-handled *numerical* inequalities."""
import json,resource,os
from hashlib import sha256
from math import gcd,isqrt,lcm,prod
from fractions import Fraction as F
from pathlib import Path
resource.setrlimit(resource.RLIMIT_AS,(180*2**20,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(8,8))
os.nice(19)
os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
name=Path(__file__).resolve().parent.parent/'sweep-primitive-heavy12-even-rank-v1.actual.json'
raw=name.read_bytes(); sh=lambda b:sha256(b).hexdigest()
assert not name.is_symlink() and sh(raw)=='e0316982b481c0f69f25bca2cafab3e4a15753dacd43a2a52b0346c1c862a2f8'
data=json.loads(raw)['rows']; assert len(data)==12
def fib(n):
    if n==0:return (0,1)
    x,y=fib(n//2); c,d=x*(2*y-x),x*x+y*y
    return (c,d) if n%2==0 else (d,c+d)
def dv(n):return sorted({i for d in range(1,isqrt(n)+1) if n%d==0 for i in (d,n//d)})
def hashN(n):return sh(n.to_bytes(max(1,(n.bit_length()+7)//8),'big'))
def fac(x):
    out=set()
    for i in range(2,isqrt(x)+1):
        if i*i>x:break
        while x%i==0:out.add(i);x//=i
    if x>1:out.add(x)
    return out
small={i for i in range(2,1002) if fac(i)=={i}}
assert len(small)==168
sW=prod(small); ws=lambda S:prod(F(p-1,p) for p in S)
rows=[]
for x in data:
    n,m,o=x['n'],x['lowerIndex'],x['upperIndex']; a,b=(1000000,1618033) if m==n+1 else (1618034,1000000)
    f,g=fib(m)[0],fib(o)[0]; assert n*2+1==m+o and f*a>=g*b
    L,U=set(x['exactKnownLower']),set(x['exactKnownUpper'])
    assert all(f%q==0 and fac(q)=={q} for q in L) and all(g%q==0 and fac(q)=={q} for q in U)
    assert not L&U and {q for q in small if f%q==0}<=L
    evidence=x['alternative']['refined']['rankEvidence']; wheel=sW*prod(L); ops=0; rawS=set(); PP=F(1); k0=0
    for r in dv(m):
        t=lcm(*(fib(d)[0] for d in dv(r)[:-1])); Fr=fib(r)[0]
        B,rr=divmod(Fr,t); assert rr==0
        for q in L|small:
            while B%q==0:B//=q
        if B<=1001: assert str(r) not in evidence; continue
        d=evidence[str(r)]; C=d['candidateBoundary']; assert hashN(B)==d['primitiveBudgetSHA256']
        AP=[q for z in (1,r-1) for q in range(z+r*max(0,1+(1001-z)//r),C,r) if gcd(q,wheel)==1]
        AP2=[q for z in (1,r-1) for j in range(C//r+1) if 1001<(q:=z+r*j)<C and
             all(q%p for p in small|L)]
        assert AP==AP2
        rawS.update(AP); ops+=len(AP)
        k=0;t=1
        while t*C<=B:k+=1;t*=C
        assert C**k<=B<C**(k+1)
        PP*=F(C-1,C)**k; k0+=k
    allcand=sorted(rawS); pp=prod(allcand); D=gcd(f,pp)
    NL=set().union(*(fac(d) for q in allcand if (d:=gcd(q,D))>1))
    assert not NL&L and all(f%q==0 and fac(q)=={q} for q in NL)
    R=[q for q in allcand if gcd(q,prod(NL))==1]; cp=prod(R); assert gcd(cp,f)==1
    up=F(a,b)*ws(U); lo=PP*ws(L|NL); diff=lo/up-1
    assert diff>0
    rows.append(dict(n=n,lower=m,upper=o,exactGap=True,relativeGapApprox=float(diff),
        exactRelativeGapSHA256=[hashN(diff.numerator),hashN(diff.denominator)],
        firstCandidateMultiplicity=ops,oldUniqueAP=len(allcand),newUniqueAP=len(R),
        newVerifiedSupport=sorted(NL),productBits=cp.bit_length(),productSHA256=hashN(cp),
        strippedCandidateGCD=1,cardinalityBoundSum=k0))
assert [z['n'] for z in rows]==[29204,23869,29347,20929,29749,26389,22868,30845,21305,21163,19550,28909]
print(json.dumps(dict(scope='Exact arithmetic on fixed 12 rows, no Lean or official verdict.',
    sourceSHA256=sh(raw), runs=rows, exactPositiveRows=len(rows),
    allUniqueCandidateChecks=sum(r['newUniqueAP'] for r in rows),
    newLowerFibonacciPrimeIncidences=sum(len(r['newVerifiedSupport']) for r in rows)),sort_keys=True,indent=2))
