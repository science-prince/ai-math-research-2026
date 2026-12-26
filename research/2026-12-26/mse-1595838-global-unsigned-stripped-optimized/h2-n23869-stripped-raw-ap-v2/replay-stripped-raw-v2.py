"""Exact bounded resource witness production for one fixed ordinary sequence comparison."""
from pathlib import Path
from hashlib import sha256
from math import gcd,isqrt,prod
from fractions import Fraction
import json,os,resource,sys
os.nice(19); os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(180*2**20,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(8,8))
sys.set_int_max_str_digits(200000)
D=Path(__file__).resolve().parent
p=D.parent/'h2-n23869-global-unsigned-v1/UNSIGNED-GLOBAL-GCD.actual.json'
d=p.read_bytes(); H=lambda z:sha256(z).hexdigest()
assert not p.is_symlink() and H(d)=='990f82528c17f92c4a64d21a41e5de73eaf88c459e3492281695d9af9c306afd'
J=json.loads(d); assert J['lowerIndex']==23870 and J['upperIndex']==23869
def fib(i):
    if i==0:return (0,1)
    a,b=fib(i//2);c,d=a*(2*b-a),a*a+b*b
    return (c,d) if i%2==0 else (d,c+d)
def shN(x):return H(x.to_bytes(max(1,(x.bit_length()+7)//8),'big'))
def prime(x):return x>1 and all(x%q for q in range(2,isqrt(x)+1))
f,g=fib(23870)[0],fib(23869)[0]
assert shN(f)==J['lowerFibonacciSHA256']
L=J['knownLower']; U=J['knownUpper']
assert sorted(set(L))==L and sorted(set(U))==U and not set(L)&set(U)
assert all(prime(q) and f%q==0 for q in L) and all(prime(q) and g%q==0 for q in U)
Q=f; G=[]
for q in L:
    v=0
    while Q%q==0:Q//=q;v+=1
    assert v>0
    G.append([q,v])
assert f==Q*prod(p**v for p,v in G) and Q.bit_length()==16212
inp=J['rankGroups']; rawCount=0; blocks=[]; weights=Fraction(1); allProduct=1; W=128
for row in inp:
    r,C,B,k=row['rank'],row['boundary'],int(row['budget']),row['maxResidualPrimeCount']
    assert all(q in L for q,v in row['removedPowers']) and C**k<=B<C**(k+1)
    weights*=Fraction(C-1,C)**k
    if C<=1002:continue
    end=C//r+1
    for i,a in enumerate([1,r-1]):
        S=[]
        for lo in range(0,end,W):
            w=min(W,end-lo)
            Wprod=prod(a+r*j for j in range(lo,lo+w))
            assert Wprod>1 and gcd(Q,Wprod)==1
            inv=pow(Q,-1,Wprod); assert 0<inv<Wprod and Q*inv%Wprod==1
            S.append((lo,w,inv,Wprod))
        assert S[0][0]==0 and S[-1][0]+S[-1][1]==end
        assert all(x[0]+x[1]==y[0] for x,y in zip(S,S[1:]))
        p1=prod(w for _,_,_,w in S)
        p2=prod(map(lambda j:a+r*j,range(end)))
        assert p1==p2
        allProduct*=p1; rawCount+=end
        blocks.append(dict(rank=r,boundary=C,phase=i,anchor=a,length=end,
            productSHA256=shN(p1),
            chunks=[dict(lo=lo,width=w,inv=str(inv),productSHA256=shN(wprod)) for lo,w,inv,wprod in S]))
assert len(blocks)==40 and rawCount==19594 and gcd(Q,allProduct)==1
th=Fraction(1000000,1618033)*prod(Fraction(p-1,p) for p in U)
lo=weights*prod(Fraction(p-1,p) for p in L)
gap=lo-th
assert gap>0 and [shN(gap.numerator),shN(gap.denominator)]==J['newGapSHA256']
out=dict(scope='Ordinary bounded exact arithmetic, no Lean or hosted verification.',
    inputSHA256=H(d),lowerFibSHA256=shN(f),strippedQuotient=str(Q),strippedQuotientSHA256=shN(Q),
    strippedBits=Q.bit_length(),lowerPowers=G,knownUpper=U,
    distinctRankPhases=len(blocks),rawExpandedSlots=rawCount,wholeProductGCD=gcd(Q,allProduct),
    wholeProductBits=allProduct.bit_length(),wholeProductSHA256=shN(allProduct),
    exactComparisonGapSHA256=[shN(gap.numerator),shN(gap.denominator)],maxChunkWidth=W,
    exactChunkCount=sum(len(z['chunks']) for z in blocks),phases=blocks)
print(json.dumps(out,sort_keys=True,indent=2))
