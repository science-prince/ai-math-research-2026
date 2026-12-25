"""Independently verify the two frozen rank-stratum replay tables, offline."""
from collections import Counter
from hashlib import sha256
from math import gcd,isqrt,lcm,prod
from pathlib import Path
import json,os,resource,sys
os.nice(19)
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(100*1024**2,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(5,5))
sys.set_int_max_str_digits(0)
root=Path(__file__).resolve().parent
def rank_gate(p,r):
    d=p-1 if p%5 in (1,4) else p+1
    return d%r==0 and ((d%(2*r)==0) if p%4==1 else (d%(2*r)!=0))

checked_test_primes=0
for p in range(7,3501,2):
    if not all(p%d for d in range(2,isqrt(p)+1)):continue
    a,b=1,1
    for r in range(1,p+2):
        if a==0: break
        a,b=b,(a+b)%p
    else: raise AssertionError(p)
    assert rank_gate(p,r),(p,r)
    checked_test_primes+=1

def get(n,d):
    b=(root/n).read_bytes()
    assert sha256(b).hexdigest()==d,n
    return b

B=1001
primes=tuple(p for p in range(2,B+1) if all(p%i for i in range(2,isqrt(p)+1)))
assert len(primes)==168
rank={}
for p in primes:
    a,b=1,1
    for r in range(1,2*p+3):
        if a==0:
            rank[p]=r; break
        a,b=b,(a+b)%p
    else: raise AssertionError(p)
primes_at_rank={r:prod(p for p in primes if rank[p]==r) for r in set(rank.values())}
base=get('h2-route-4501-31504-v1.bin','276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4')
higher=dict((n,m) for n,b,m,L,U,stats in json.loads(get('rank-residual-upper-trim.table.json','9637326dd1a1a65f638c4c71cf796eee3069718990a9ae2da82d9d5cbbdfba18')) if base[n-4501]==255)
assert len(higher)==263
def divisors(x):
    y=[d for d in range(1,isqrt(x)+1) if x%d==0]
    return set(y)|{x//d for d in y}
rd={m:divisors(m) for m in higher.values()}
needed=set().union(*rd.values(),{2*n+1-m for n,m in higher.items()})
F={}
a,b=0,1
for n in range(max(needed)+1):
    if n in needed: F[n]=a
    assert not (n and n in needed) or a<=(1<<(7*n//10))
    a,b=b,a+b
ranks=set().union(*rd.values())
proper={r:divisors(r)-{r} for r in ranks}
caps={}
for r in ranks:
    exact_lcm=lcm(*(F[d] for d in proper[r]))
    S=primes_at_rank.get(r,1)
    assert gcd(S,exact_lcm)==1 and F[r]%(exact_lcm*S)==0
    caps[r]={'exp':(1<<(7*r//10))//S,'exact':F[r]//(S*exact_lcm)}
front={}
for n,m in higher.items():
    for j in (m,2*n+1-m):
        s=[p for p in primes if F[j]%p==0]
        assert s==[p for p in primes if j%rank[p]==0]
        front[j]=(prod(p-1 for p in s),prod(s))

outputs={}
cache={}
for mode,h in [('exp','e0ec86a49e466b1482a271e2d9f5677b972a6166105dd349b58cdd69faceea6b'),
               ('exact','1df3b10c615c3c83c18389a19c8e38e4911e0125fa88e4feab7cecde4caca7b3')]:
    data=json.loads(get(f'rank-stratified-signed-twoadic-{mode}-v2.table.json',h))
    assert {n:m for n,m,passed,total,rows,sig in data}==higher
    outcome=[];counts=Counter()
    for n,m,passed,total,rows,sig in data:
        A,D=front[m]
        U,V=front[2*n+1-m]
        flagged={r:(j,P) for r,j,P in rows}
        assert len(flagged)==len(rows) and set(flagged)=={r for r in rd[m] if caps[r][mode]>B}
        assert sum(j for r,j,P in rows)==total
        for r,j,P in rows:
            key=(mode,r,j,P)
            if key not in cache:
                M=2*r if r%2 else r
                L=sorted(p for off in (-1,1)
                         for p in range((B+1-off+M-1)//M*M+off,P+1,M) if gcd(p,30030)==1 and rank_gate(p,r))
                assert len(L)==j+1 and L[-1]==P and len(set(L))==len(L)
                D0=prod(L[:-1]);N0=prod(p-1 for p in L[:-1])
                assert D0<=caps[r][mode]<D0*P
                cache[key]=N0,D0
            a,d=cache[key]
            A*=a;D*=d
        p,q=(1618033,10**6) if m==n+1 else (10**6,1618034)
        left,right=p*A*V,q*U*D
        assert sha256(json.dumps([str(left),str(right)],separators=(',',':')).encode()).hexdigest()==sig
        assert passed==(left>right)
        if passed:
            assert A*V*F[m]>U*D*F[2*n+1-m]
            outcome.append(n)
        counts.update(rows=1,rank_strata=len(rows),candidate_slots=total)
    outputs[mode]={'count':len(outcome),'insideVerifiedPrefix':[j for j in outcome if j<=5684],
                   'counts':counts,'caseListSHA':sha256(json.dumps(outcome,separators=(',',':')).encode()).hexdigest(),
                   'caseList':outcome}
assert outputs['exp']['count']==159 and outputs['exact']['count']==180
assert set(outputs['exp']['caseList'])<=set(outputs['exact']['caseList'])
assert outputs['exp']['insideVerifiedPrefix']==outputs['exact']['insideVerifiedPrefix']==[4543,4964,4969,5144,5225,5383]
old=json.loads(get('rank-stratified-small-cutoff-exact-v1.table.json','4ae05221fe81ce35cbaae200a9ba0ba7d7a4fcb04ae442e27d01a210824f35cb'))
assert {n for n,m,b,t,r,s in old if b}<=set(outputs['exact']['caseList'])
print(json.dumps({'smallPrimeRankGateChecks':checked_test_primes,'scope':'second exact integer replay: linear Fibonacci, independent modular ranks, all proper divisors LCM, merged residue streams; not Lean','ranks':len(ranks),'frontEndpoints':len(front),'results':outputs},sort_keys=True))
