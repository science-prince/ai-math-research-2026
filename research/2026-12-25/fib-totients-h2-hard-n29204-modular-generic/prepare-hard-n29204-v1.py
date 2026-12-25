"""Freeze and independently validate the heaviest original residual row, no Lean."""
from pathlib import Path
from hashlib import sha256
from math import prod, gcd, isqrt
from fractions import Fraction
import json, os, resource
os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(100*2**20,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(5,5))
P=Path(__file__).resolve().parent
T=P/'h2-adaptive-minimum-cutoff-exact.table.json'
digest=lambda b:sha256(b).hexdigest()
data=T.read_bytes()
assert digest(data)=='e968dd4151ce69a0480a7fd4c69d2f7e5c6136473b8e3a5f957d77747f028e37'
n,B,m,L,U,ranks=next(e for e in json.loads(data) if e[0]==29204)
assert m==n and B==1793133 and B%4==1 and ranks==[49,149]
src=f'''import WiderH2AdaptiveDevCore

namespace WiderHardCase29204V1
open WiderResidualData WiderResidualBatch

def r : Row := ⟨{n},{B},false,{L},{U}⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem boundGate : [r].all staticBounds = true := by decide +kernel
#print axioms boundGate

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem primeGate : [r].all primeLists = true := by decide +kernel
#print axioms primeGate

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem smallGate : [r].all (fun q => decide (smallCoprime q)) = true := by decide +kernel
#print axioms smallGate

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem wheelGate : [r].all wheeled = true := by decide +kernel
#print axioms wheelGate

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem gapGate : [r].all (fun q => decide q.cheapGap) = true := by decide +kernel
#print axioms gapGate

theorem certified : (Nat.fib 29204).totient ≠ (Nat.fib 29205).totient :=
  allCertified [r] boundGate primeGate smallGate wheelGate gapGate 29204 (by decide)
#print axioms certified

end WiderHardCase29204V1
'''.encode()
def fib(n):
    a,b=0,1
    for bit in bin(n)[2:]:
        c=a*(2*b-a);d=a*a+b*b
        a,b=(c,d) if bit=='0' else (d,c+d)
    return a
q0,q1=0,1
for _ in range(n):q0,q1=q1,q0+q1
f,g=fib(n),fib(n+1)
assert (f,g)==(q0,q1)
def isp(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
assert sorted(set(L))==L and sorted(set(U))==U
for N,S in [(f,L),(g,U)]:
    assert all(p<=B and isp(p) and N%p==0 for p in S)
C=f
for p in L:
    for _ in range(64):
        if C%p:break
        C//=p
assert all(C%p for p in range(2,1002) if isp(p))
dset=set()
for k in range(1,isqrt(n)+1):
    if n%k==0:dset.update((k,n//k))
active=sorted(d for d in dset if gcd(C,fib(d))>1)
assert [d for d in active if not any(k<d and d%k==0 for k in active)]==ranks
W=30030
stats=[]
for r in ranks:
    s=r if r%2==0 else 2*r
    for a in (1,s-1):
        lo=max(0,(1001-a)//s+1);hi=max(0,(B-a)//s+1)
        found=0
        for i in range(lo,hi):
            x=a+i*s
            if gcd(x,W)==1:
                assert gcd(C,x)==1
                found+=1
        stats.append([r,s,a,lo,hi,hi-lo,found])
d=2
cap=(100*(7*n//10))//(((B+1)**100).bit_length()-1)
assert f<(B+1)**(cap+1)
X=prod(p-1 for p in U)*prod(L);Y=prod(p-1 for p in L)*prod(U)
assert 1000000*g<=1618034*f
assert (B+d*cap)*(g*X)**d<B*(f*Y)**d
left=(B+d*cap)*(1618034*X)**d;right=B*(1000000*Y)**d
assert left<right
relative=Fraction(right-left,right)
out=P/'h2-cached-segments-v79/WiderHardCase29204V1.lean'
out.open('xb').write(src)
q={'scope':'static exact singleton source and independent integer arithmetic; not Lean or stock',
   'source':[out.name,len(src),digest(src)],'exactRow':[n,B,m,L,U,ranks],'caseWindow':[n,n],
   'approach':'same frozen V75 strict baseline with line-marked five gates, no arithmetic substitution',
   'staticApproximateAPProxy':sum(2*(B//s+1) for r,s in [(r,2*r) for r in ranks]),
   'exactAPCellsBeforeWheel':sum(x[-2] for x in stats),'exactCheckedWheelCells':sum(x[-1] for x in stats),
   'exactStreams':stats,'cheapRelativeGap':[relative.numerator,relative.denominator],'cutoffExponentCap':cap,
   'tableSHA256':digest(data),'previousContiguousTotal':6304}
print(json.dumps(q,sort_keys=True))
