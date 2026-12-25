"""Independent full replay: linear Fibonacci, prime sieve and exact unsigned AP streams."""
from hashlib import sha256
from math import gcd,isqrt,lcm,prod
from pathlib import Path
from functools import lru_cache
import bisect,json,os,resource,sys
os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(110*2**20,)*2);resource.setrlimit(resource.RLIMIT_CPU,(8,8))
sys.set_int_max_str_digits(0)
p=Path(__file__).resolve().parent
def load(k,s):
    b=(p/k).read_bytes();assert sha256(b).hexdigest()==s,k;return b
base='e968dd4151ce69a0480a7fd4c69d2f7e5c6136473b8e3a5f957d77747f028e37'
primary='173f56c615d7d4c506b4d30582d1c1a8e131d4a5a93590f05e9db772a429a182'
T=json.loads(load('h2-adaptive-minimum-cutoff-exact.table.json',base))
result=json.loads(load('rank-stratified-adaptive-unsigned-screen-v1.raw.log',primary));A=result['table']
assert len(T)==len(A)==454 and [r[0] for r in T]==[a[0] for a in A]
limit=max([100000,*[a[2] for a in A],*[q for n,B,m,L,U,R in T for q in L+U]])
sieve=bytearray(b'\x01')*(limit+1);sieve[:2]=b'\0\0'
for d in range(2,isqrt(limit)+1):
    if sieve[d]:sieve[d*d::d]=b'\0'*(1+(limit-d*d)//d)
ps=[d for d in range(2,limit+1) if sieve[d]]
smallLCM=lcm(*range(1,1002))
@lru_cache(maxsize=4096)
def divisors(m):
    return tuple(d for i in range(1,isqrt(m)+1) if m%i==0 for d in ((i,m//i) if i*i!=m else (i,)))
need={d for n,_,m,L,U,R in T for d in (*divisors(m),n,n+1)}
F={};x,y=0,1
for j in range(max(need)+1):
    if j in need:F[j]=x
    x,y=y,x+y
assert set(F)==need
@lru_cache(maxsize=4096)
def bound_prime(G):
    if G<2 or G>10**10:return False
    if G<=limit:return bool(sieve[G])
    return all(G%q for q in ps[:bisect.bisect_right(ps,isqrt(G))])
@lru_cache(maxsize=4096)
def maxdiv_lcm(d):
    div=[v for v in divisors(d) if v<d]
    return lcm(*(F[v] for v in div if sieve[d//v]))
def unsigned_stream(rank,B):
    assert rank>=3
    s=lcm(rank,2);a,b=1,s-1
    i=a+(1+(B-a)//s)*s; j=b+(1+(B-b)//s)*s
    while True:
        if i<j:q=i;i+=s
        else:q=j;j+=s
        if gcd(q,30030)==1:yield q
certified=[];prime_checks=0;visited=0;no_wheel_missing=0;removed_L=0;removed_U=0
for actual,source in zip(A,T):
    n,old,B,proxy0,proxy1,uns_vis,encoded,marginSHA,records=actual
    nn,old0,m,L,U,rs=source; k=2*n+1-m
    assert n==nn and old==old0 and 1001<=B<old
    fm=F[m];fk=F[k]; C=fm; stripped=1
    assert len(set(L))==len(L) and len(set(U))==len(U)
    for q in L:
        assert sieve[q] and fm%q==0
        v=0
        while C%q==0:C//=q;stripped*=q;v+=1
        assert 1<=v<=64
    assert fm==C*stripped
    assert all(sieve[q] and fk%q==0 for q in U)
    all_small=ps[:bisect.bisect_right(ps,B)];prime_checks+=len(all_small)
    assert all(C%q for q in all_small)
    assert gcd(C,smallLCM)==1
    dd=divisors(m)
    cover=[d for d in dd if gcd(C,F[d])>1]
    mins=sorted(d for d in cover if all(d%t for t in cover if t<d));assert mins==rs
    for d in mins:
        s=(4 if m%2 else 2 if d%2 else 1)*d
        b=2*d-1 if m%2 else s-1
        for a in (1,b):
            first=a+(1+(1001-a)//s)*s
            K=1
            for q in range(first,B+1,s):
                if gcd(q,30030)==1:
                    K=(K*q)%C
                    no_wheel_missing+=1
            assert gcd(C,K)==1
    rowlog=[];N=prod(q-1 for q in L);D=prod(L); row_visits=0
    for d in sorted(dd):
        fd=F[d];dd0=maxdiv_lcm(d);G=gcd(C,fd//dd0);assert fd%dd0==0
        if G==1:continue
        if bound_prime(G):
            assert G>B;N*=G-1;D*=G;rowlog.append([d,G.bit_length(),0,G]);continue
        if G<=B:rowlog.append([d,G.bit_length(),0,0]);continue
        P=1;Q=1
        for visits,q in enumerate(unsigned_stream(d,B),1):
            if Q*q>G:break
            P*=q-1;Q*=q
        assert Q<=G<Q*q
        N*=P;D*=Q;row_visits+=visits
        rowlog.append([d,G.bit_length(),visits,q])
    assert rowlog==records and row_visits==uns_vis
    visited+=row_visits
    au,du=prod(q-1 for q in U),prod(U)
    a,b=(1618033,1000000) if m==n+1 else (1000000,1618034)
    left,right=a*N*du,b*au*D
    assert a*fk<=b*fm and left>right and fm*N*du>fk*au*D
    assert sha256(str(left-right).encode()).hexdigest()==marginSHA
    tooL=sum(q>B for q in L);tooU=sum(q>B for q in U);removed_L+=tooL;removed_U+=tooU
    certified.append((n,B,encoded,tooL,tooU,marginSHA))
print(json.dumps({'scope':'454 independent exact offline arithmetic replays, not a Lean or stock verdict',
    'sourceInputSHA256':base,'screenSHA256':primary,'verifiedCases':len(certified),
    'strictlyReducedCutoffCases':len(certified),'primeSieveLimit':limit,
    'directPrimeDivisibilityChecks':prime_checks,'modularWheelProductCells':no_wheel_missing,
    'unsignedStreamVisits':visited,'knownLowerPrimeOccurrencesAboveCut':removed_L,'knownUpperPrimeOccurrencesAboveCut':removed_U,
    'cutoff1001Cases':sum(x[1]==1001 for x in certified),'originalHighCutoff1001Cases':sum(x[1]==1001 and x[2]==255 for x in certified),
    'rowTranscriptSHA256':sha256(json.dumps(certified,separators=(',',':')).encode()).hexdigest()},sort_keys=True))
