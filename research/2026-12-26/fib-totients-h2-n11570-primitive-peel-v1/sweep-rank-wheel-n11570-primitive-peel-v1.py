"""Exact alternative original n=11570 inequality; no new Lean case."""
from fractions import Fraction
from hashlib import sha256
from heapq import heapify, heappop, heappush
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import json, os, resource

os.nice(19)
os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(128*2**20,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(24,24))
P=Path(__file__).resolve().parent
def sh(b):return sha256(b).hexdigest()
def hn(x):return sh(x.to_bytes(max(1,(x.bit_length()+7)//8),'big'))
n,m=11570,11571
table=(P/'h2-adaptive-minimum-cutoff-exact.table.json').read_bytes()
assert sh(table)=='e968dd4151ce69a0480a7fd4c69d2f7e5c6136473b8e3a5f957d77747f028e37'
route=(P/'h2-route-4501-31504-v1.bin').read_bytes()
assert sh(route)=='276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4'
assert route[n-4501]==255
row=next(a for a in json.loads(table) if a[0]==n)
assert row[:3]==[n,751805,m]
def is_prime(x):return x>=2 and all(x%a!=0 for a in range(2,isqrt(x)+1))
S=[x for x in range(2,1002) if is_prime(x)];wheel=prod(S)
assert len(S)==168
F=[0,1]
while len(F)<=m:F.append(F[-1]+F[-2])
def dv(x):return sorted({d for j in range(1,isqrt(x)+1) if x%j==0 for d in (j,x//j)})
R=dv(m)
upper=set(row[4])|{p for p in S if F[n]%p==0}
lowerSmall={p for p in S if F[m]%p==0}
lowerAll=set(row[3])|lowerSmall
assert all(is_prime(p) and F[n]%p==0 for p in upper)
assert all(is_prime(p) and F[m]%p==0 for p in lowerAll)
assert upper.isdisjoint(lowerAll)
knownRanks={p:min(r for r in R if F[r]%p==0) for p in lowerAll-lowerSmall}
assert len(knownRanks)==5
assert all(all(F[d]%p for d in range(1,r)) for p,r in knownRanks.items())
hi,lo=1000000,1618033
assert lo*F[n]<=hi*F[m]
def w(p):return Fraction(p-1,p)
def ap(r):
    d=(4 if r%2 else 1)*r
    return d,(1,2*r-1 if r%2 else d-1)
def gen(r,skip):
    d,a=ap(r)
    H=[(k+d*max(0,(1001-k)//d+1),i) for i,k in enumerate(a)]
    heapify(H);last=0
    while True:
        q,i=heappop(H);heappush(H,(q+d,i))
        if q>last and q not in skip and gcd(q,wheel)==1 and q%5 in ((1,4) if i==0 else (2,3)):
            last=q;yield q

def budget(r,peel):
    ds=[d for d in dv(r) if d<r]
    old=lcm(*(F[d] for d in ds))
    maxDel=lcm(*(F[r//p] for p in dv(r) if is_prime(p)))
    assert old==maxDel and F[r]%old==0
    add=sorted(p for p,t in knownRanks.items() if peel and t==r)
    assert all(old%p!=0 for p in add)
    b=F[r]//old
    powers={}
    for p in sorted(set(S+add)):
        cnt=0
        while b%p==0:b//=p;cnt+=1
        if cnt:powers[p]=cnt
    assert b>=1 and b*old*prod(p**v for p,v in powers.items())==F[r]
    return b,old,powers,ds

def model(primitive,peel,limit=64):
    skip=lowerAll if peel else lowerSmall
    ub=Fraction(hi,lo)*prod(w(p) for p in sorted(upper))/prod(w(p) for p in sorted(skip))
    options={}
    for r in R:
        b,*_=budget(r,peel)
        if b<=1001:continue
        Z=[[1,1,0,0,0] for k in range(limit+1)]
        for j,q in enumerate(gen(r,skip),1):
            rem=((b if primitive else F[r])%q) if j<=limit else None
            for k,t in enumerate(Z):
                if t[3]:continue
                if j<=k:
                    t[4]+=1
                    if rem!=0:continue
                if t[1]*q>b:t[3]=q
                else:t[0]*=q-1;t[1]*=q;t[2]+=1
            if all(t[3] for t in Z):break
        O=[(Fraction(a,b),i,c,j) for a,b,i,c,j in Z]
        assert all(a[0]<=b[0] and a[3]<=b[3] for a,b in zip(O,O[1:]))
        options[r]=O
    return ub, options

def report(g):
    return dict(passExact=g>0,marginApprox=float(g),
                marginSign=(g>0)-(g<0),
                marginNumeratorMagnitudeSHA256=hn(abs(g.numerator)),
                marginDenominatorSHA256=hn(g.denominator))

def uniform(ub,M,k):
    T=[a[k] for a in M.values()]
    return dict(report(prod(x[0] for x in T)-ub),
                actualProbes=sum(x[3] for x in T),
                rankCount=len(T),prefixFactors=sum(x[1] for x in T))

def greedy(ub,M):
    K={r:0 for r in M};product=prod(z[0][0] for z in M.values());moves=[]
    while product<=ub:
        candidates=[]
        for r,z in M.items():
            k=K[r];x,*_,c=z[k]
            for q in range(k+1,len(z)):
                y,*_,d=z[q]
                if y>x:
                    assert d>c
                    candidates.append(((y/x-1)/(d-c),-r,-q,y/x,d-c))
        assert candidates
        _,rr,qq,a,inc=max(candidates)
        r,q=-rr,-qq;moved=K[r];K[r]=q;product*=a
        moves.append([r,moved,q,inc])
    while True:
        old=K.copy()
        for r,k in sorted(K.items(),key=lambda z:(-z[1],z[0])):
            pref=product/M[r][k][0]
            for j in range(k):
                wj=M[r][j][0]
                if pref*wj>ub:
                    K[r]=j;product=pref*wj;break
        if old==K:break
    assert product==prod(M[r][k][0] for r,k in K.items())
    return product,K,moves

def audit(ub,M,weight,K):
    """Independent candidate coverage up to the chosen boundary: no merge or option cache."""
    evidence={}
    total=Fraction(1)
    for r in R:
        b,lam,powers,ds=budget(r,True)
        if b<=1001:
            assert r not in K
            evidence[r]=dict(budget=b,properDivisors=ds,lcmSHA256=hn(lam),peeledPrimePowers=powers)
            continue
        k=K[r]
        target,ct,c,checks=M[r][k]
        d0, aa=ap(r)
        cs=[]
        for i,a in enumerate(aa):
            for j in range(max(0,(1001-a)//d0+1),(c-a)//d0+1):
                q=a+d0*j
                if q not in lowerAll and not any(q%p==0 for p in S):
                    if (q%5 in (1,4)) if i==0 else (q%5 in (2,3)):
                        cs.append(q)
        # Even ranks relevant here are absent; check inclusion independent of that fact.
        Q=sorted(set(cs))
        assert Q and Q[-1]==c and len(Q)>=checks
        kept=[q for j,q in enumerate(Q,1) if j>k or b%q==0]
        assert kept[-1]==c
        prefix=kept[:-1]
        assert prod(prefix)<=b<c*prod(prefix) and len(prefix)==ct
        t=prod(w(q) for q in prefix)
        assert t==target and checks==min(k,len(Q))
        assert len(prefix)==len(set(prefix))
        total*=t
        evidence[r]=dict(budgetSHA256=hn(b),budgetBits=b.bit_length(),
                         lcmSHA256=hn(lam),properDivisors=ds,peeledPrimePowers=powers,
                         exactChecks=checks,candidateBoundary=c,
                         prefixSize=len(prefix),prefixProductSHA256=hn(prod(prefix)),
                         eligibleCandidateCountThroughBoundary=len(Q),
                         sampledZeroCandidates=[q for q in Q[:k] if b%q==0])
    assert total==weight and total>ub
    return evidence

models={}
for name,prim,peel in [('rawF',False,False),('primitiveBudget',True,False),
                       ('rawFwithKnownLower',False,True),('primitiveWithKnownLower',True,True)]:
    ub,M=model(prim,peel,64)
    models[name]={k:uniform(ub,M,k) for k in (0,8,16,24,32,64)}
W,K,moves=greedy(ub,M)
evidence=audit(ub,M,W,K)
actual=sum(M[r][k][3] for r,k in K.items())
assert W>ub and actual<models['primitiveWithKnownLower'][32]['actualProbes']
print(json.dumps(dict(scope='exact independent alternative n11570 only; no new Lean or stock',
    n=n,lowerIndex=m,upperIndex=n,knownUpper=sorted(upper),knownLower=sorted(lowerAll),
    knownLargeLowerLeastRanks=knownRanks,rootIndices=R,ratioBound=[hi,lo],
    adaptive=dict(report(W-ub),actualProbes=actual,rankProbeLimits=K,moves=moves,rankEvidence=evidence),
    uniform=models,tableSHA256=sh(table),routeSHA256=sh(route)),sort_keys=True,indent=2))
