"""Exact finite replay, not a Lean, hosted, or performance result."""
import json,os,resource,sys
from math import gcd,isqrt,lcm,prod
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
sys.set_int_max_str_digits(100000)
os.nice(19)
os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(180*2**20,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(8,8))
D=Path(__file__).resolve().parent
filename=D.parent/'h2-n23869-even-rank-data-v1/DATA.actual.json'
raw=filename.read_bytes()
H=lambda b:sha256(b).hexdigest()
assert not filename.is_symlink() and H(raw)=='d7ad6f0f525a55e71e113e85e69d74ada02a787b556ee80203f2817d87758dc2'
J=json.loads(raw)
i,m=23869,23870
assert (i,m)==(J['upperIndex'],J['lowerIndex'])
def prime(q):
    return q>1 and all(q%d for d in range(2,isqrt(q)+1))
def fib(n):
    if n==0:return (0,1)
    a,b=fib(n//2)
    c,d=a*(2*b-a),a*a+b*b
    return (c,d) if n%2==0 else (d,c+d)
def ns(n):
    return max(1,(n.bit_length()+7)//8)
def hexsha(n):
    return H(n.to_bytes(ns(n),'big'))
def weight(q):
    return Fraction(q-1,q)
f,g=fib(m)[0],fib(i)[0]
x,y=0,1
for _ in range(m-1): x,y=y,x+y
assert (g,f)==(x,y) and 1618033*g<=1000000*f
L0=set(J['exactKnownLower']); U=set(J['exactKnownUpper'])
new={347821,1288981,20910121}
W={q for q in range(2,1002) if prime(q)}
assert not new&L0 and not U&(new|L0) and len(W)==168
L=sorted(L0|new)
assert all(prime(q) and f%q==0 for q in L) and all(prime(q) and g%q==0 for q in U)
assert {q for q in W if f%q==0}<=L0
assert [(q,next(r['rank'] for r in J['groups'] if fib(r['rank'])[0]%q==0)) for q in sorted(new)]==[(347821,682),(1288981,11935),(20910121,11935)]
smallWheel=prod(W)
combinedWheel=prod([*sorted(W),*L])
rs=sorted({j for d in range(1,isqrt(m)+1) if m%d==0 for j in (d,m//d)})
assert len(rs)==32 and rs==[z['rank'] for z in J['groups']]
out=[]; distinctOld=set(); distinctNew=set(); weightProof=Fraction(1); weightOld=Fraction(1); totalRaw=0; prodAP=1
for z in J['groups']:
    r,c,B=z['rank'],z['boundary'],int(z['budget']); assert r>0 and c>1001 and B>0
    integers=[a+r*j for a in (1,r-1) for j in range(c//r+1) if 1001<a+r*j<c]
    totalRaw+=len(integers)
    oldSet={q for q in integers if gcd(q,smallWheel)==1 and q not in L0}
    newList=[q for q in integers if gcd(q,combinedWheel)==1]
    # Independent prefilter replay: start each phase at the exact first integer above threshold,
    # use direct wheel divisibility and compute the endpoint as an exclusive progression.
    V=[q for a in (1,r-1) for q in range(a+r*max(0,1+(1001-a)//r),c,r)
        if all(q%d for d in W) and all(q%d for d in L)]
    assert V==newList
    P=prod(newList); prodAP*=P
    assert gcd(P,f)==1
    assert all(0<d<r and r%d==0 for d in z['deletions'])
    assert all(e>0 and q in (W|L0) and prime(q) for q,e in z['removedPowers'])
    assert fib(r)[0]==B*lcm(*(fib(d)[0] for d in z['deletions']))*prod(q**e for q,e in z['removedPowers'])
    step=1;k=0
    while step*c<=B:
        step*=c;k+=1
    assert c**k<=B<c**(k+1)
    weightProof*=weight(c)**k
    weightOld*=prod(weight(q) for q in z['prefix'])
    distinctOld.update(oldSet); distinctNew.update(newList)
    out.append(dict(rank=r,boundary=c,budget=str(B),deletions=z['deletions'],
                    removedPowers=z['removedPowers'],maxResidualPrimeCount=k,
                    rawSlots=len(integers),admittedMultiplicity=len(newList),
                    admittedUnique=len(set(newList)),admittedProductBits=P.bit_length(),
                    admittedProductSHA256=hexsha(P),admittedProductDecimal=str(P)))
oldP=prod(distinctOld); newP=prod(distinctNew)
assert len(distinctOld)==1625 and len(distinctNew)==1620 and len(out)==32
assert gcd(f,oldP)==61835666632246304612786353 and gcd(f,newP)==gcd(f,prodAP)==1
# The discarded product gcd contains no hidden primes. This check is not needed by the new proof.
d0=gcd(f,oldP)
for p in sorted(new|L0):
    while d0%p==0:d0//=p
assert d0==1
threshold=Fraction(1000000,1618033)*prod(map(weight,U))
old=weightOld*prod(map(weight,L0))
newWeight=weightProof*prod(map(weight,L))
gn=newWeight-threshold; go=old-threshold
assert gn>0 and go>0 and gn>230*go
text=dict(scope='Independent exact bounded Fibonacci totient certificate; no Lean or hosted result.',
  pinnedInputSHA256=H(raw),lowerIndex=m,upperIndex=i,lowerFibonacciBits=f.bit_length(),
  lowerFibonacciSHA256=hexsha(f),oldKnownLower=sorted(L0),knownLower=L,knownUpper=sorted(U),
  addedPrimeFactors=sorted(new),wheelFactors=[*sorted(W),*L],
  combinedWheelSHA256=hexsha(combinedWheel),rankGroups=out,
  rawAPSlots=totalRaw,strictlyNoPrimalityAssumptionsOnCandidates=True,
  oldWheelCandidateCount=len(distinctOld),knownWheelCandidateCount=len(distinctNew),
  oldWheelProductBits=oldP.bit_length(),wholeOldProductGCD=str(gcd(f,oldP)),
  knownWheelUniqueProductBits=newP.bit_length(),knownWheelFullProductBits=prodAP.bit_length(),
  knownWheelFullProductGCD=gcd(f,prodAP),knownWheelFullProductSHA256=hexsha(prodAP),
  residualCountCapSum=sum(rr['maxResidualPrimeCount'] for rr in out),
  oldGapApprox=float(go),newGapApprox=float(gn),relativeGapApprox=float(newWeight/threshold-1),
  verifiedGapRatioExceeds230=True,oldGapSHA256=[hexsha(go.numerator),hexsha(go.denominator)],
  newGapSHA256=[hexsha(gn.numerator),hexsha(gn.denominator)])
print(json.dumps(text,sort_keys=True,indent=2))
