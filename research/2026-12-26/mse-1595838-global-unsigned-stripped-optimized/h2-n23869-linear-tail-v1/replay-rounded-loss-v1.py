"""Exact directed rounding for the fixed finite Fibonacci comparisons; no compiled Lean."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from math import lcm,prod,isqrt
import json,resource,os
resource.setrlimit(resource.RLIMIT_AS,(180*2**20,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(8,8))
os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
D=Path(__file__).resolve().parent.parent
def read(p,w):
    b=p.read_bytes(); assert not p.is_symlink() and sha256(b).hexdigest()==w
    return json.loads(b)
R='e0316982b481c0f69f25bca2cafab3e4a15753dacd43a2a52b0346c1c862a2f8'
E='b51edd70c97a54e8b6635c1d50ae39d4c2a29a884927cce409c8ae90f06ac0ad'
J='990f82528c17f92c4a64d21a41e5de73eaf88c459e3492281695d9af9c306afd'
D0=read(D/'sweep-primitive-heavy12-even-rank-v1.actual.json',R)['rows']
E0={r['n']:r for r in read(D/'h2-n23869-global-unsigned-v1/HEAVY12-GLOBAL-UNSIGNED-GCD.actual.json',E)['runs']}
J0=read(D/'h2-n23869-global-unsigned-v1/UNSIGNED-GLOBAL-GCD.actual.json',J)
def fib(n):
    if n==0:return (0,1)
    a,b=fib(n//2); c,d=a*(2*b-a),a*a+b*b
    return (c,d) if n%2==0 else (d,c+d)
def divs(n):return sorted({d for j in range(1,isqrt(n)+1) if n%j==0 for d in (j,n//j)})
def h(n):return sha256(n.to_bytes(max(1,(n.bit_length()+7)//8),'big')).hexdigest()
def w(xs):return prod(F(p-1,p) for p in xs)
def lower(parts,L,U,ratio,n):
    q=1000000; Q=0; weight=F(1); s=F(0); K=[]
    for r,k,c in parts:
        u=(q*k+c-1)//c
        assert (u-1)*c < q*k <= u*c
        Q+=u
        s+=F(k,c)
        weight*=F(c-1,c)**k
        K.append([r,k,c,u])
    L0=1-F(Q,q); unrounded=1-s
    assert L0<=unrounded<=weight
    upper=ratio*w(U)
    z=L0*w(L)/upper-1
    assert z>0
    return dict(n=n, roundedSum=Q, scale=q, exactPositive=True,
        denominatorBits=[weight.denominator.bit_length(),unrounded.denominator.bit_length(),L0.denominator.bit_length()],
        gapApprox=float(z),exactGapSHA256=[h(z.numerator),h(z.denominator)],rankData=K)
pp=[(x['rank'],x['maxResidualPrimeCount'],x['boundary']) for x in J0['rankGroups']]
center=lower(pp,J0['knownLower'],J0['knownUpper'],F(1000000,1618033),23869)
assert center['roundedSum']==1717 and center['denominatorBits']==[16087,351,20]
out=[]
for r in D0:
    n,m,o=r['n'],r['lowerIndex'],r['upperIndex']; L0=r['exactKnownLower']; L=set(L0)|set(E0[n]['newVerifiedSupport'])
    P=[]
    for rr,z in r['alternative']['refined']['rankEvidence'].items():
        a=int(rr); C=z['candidateBoundary']; Q=fib(a)[0]//lcm(*(fib(i)[0] for i in divs(a)[:-1]))
        for q in L0:
            while Q%q==0:Q//=q
        assert h(Q)==z['primitiveBudgetSHA256']
        k=0;t=1
        while t*C<=Q:t*=C;k+=1
        P.append((a,k,C))
    frac=F(1000000,1618033) if m==n+1 else F(1618034,1000000)
    out.append(lower(P,L,r['exactKnownUpper'],frac,n))
assert len(out)==12
print(json.dumps(dict(scope='Numerical rounded Bernoulli tail only; no Lean or official verification.',
    n23869=center,hard12=out,exactPositiveHard12=len(out),inputSHA256=[J,R,E]),sort_keys=True,indent=2))
