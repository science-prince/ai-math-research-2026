"""Exact per-rank fixed-family probe-budget allocation for one bounded comparison."""
import json,os,resource,time
from fractions import Fraction
from hashlib import sha256
from math import gcd,isqrt,lcm,prod
from pathlib import Path
os.nice(19)
os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(200*2**20,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(12,12))
T=time.monotonic()
def h(b):return sha256(b).hexdigest()
def bign(x):return x.to_bytes(max(1,(x.bit_length()+7)//8),'big')
def bigh(x):return h(bign(x))
def fib(n):
    if not n:return (0,1)
    a,b=fib(n//2)
    c,d=a*(2*b-a),a*a+b*b
    return (d,c+d) if n%2 else (c,d)
def prime(q):
    return q>=2 and all(q%d for d in range(2,isqrt(q)+1))
def ds(n):
    return sorted({m for d in range(1,isqrt(n)+1) if n%d==0 for m in (d,n//d)})
def weight(q):return Fraction(q-1,q)
P=Path(__file__).resolve().parent
prev=(P/'sweep-primitive-heavy12-v1.actual.json').read_bytes()
assert h(prev)=='0a0e6c6bdb8ab7009c3b174737505b93c8c53bd7bda441f78279b1ee4b1ea1fb'
x,=[x for x in json.loads(prev)['rows'] if x['n']==23869]
L,U=set(x['exactKnownLower']),set(x['exactKnownUpper'])
m,o=23870,23869
f=fib(m)[0];g=fib(o)[0]; small=[i for i in range(2,1002) if prime(i)]
assert all(prime(p) and f%p==0 for p in L) and all(prime(p) and g%p==0 for p in U)
assert not L&U and len(small)==168 and g*1618033<=f*10**6
upper=Fraction(10**6,1618033)*prod(weight(p) for p in U)/prod(weight(p) for p in L)
wheel=prod(small)
def budget(r):
    F=fib(r)[0]
    Q=lcm(*(fib(d)[0] for d in ds(r) if d!=r))
    assert F%Q==0
    B=F//Q
    for p in sorted(set(small)|L):
        while B%p==0:B//=p
    return B
RB=[(r,b) for r in ds(m) if (b:=budget(r))>1001]
assert len(RB)==20
def specs(r,signed):
    if signed=='refined' and r%4==2:
        return r,[1]
    if signed=='refined' and r%4==0:
        return 2*r,[1,r-1]
    d=r if not r%2 else 4*r
    return d,[1,d-1] if not r%2 else [1,2*r-1]
def ap_stream(r,signed):
    d,a=specs(r,signed)
    q=[z+d*max(0,(1001-z)//d+1) for z in a]
    last=0
    while True:
        i=0 if len(q)==1 or q[0]<=q[1] else 1
        t=q[i];q[i]+=d
        if t==last or t in L or gcd(t,wheel)!=1:continue
        if signed and t%5 not in ((1,4) if i==0 else (2,3)):continue
        last=t
        yield t
def opts(r,B,signed):
    # Options reference the same stream and differ only in the early remainder prefix limit.
    X=[(1,1,0,0) for _ in range(65)]
    for i,q in enumerate(ap_stream(r,signed),1):
        rem=B%q if i<=64 else 0
        for k,(n,d,b,c) in enumerate(X):
            if b or (i<=k and rem):continue
            X[k]=(n,d,q,min(i,k)) if d*q>B else (n*(q-1),d*q,0,0)
        if all(z[2] for z in X):break
    C={}
    for k,(n,d,b,c) in enumerate(X):
        f=Fraction(n,d)
        if c not in C or f>C[c][0]:C[c]=(f,k,b)
    C={c:w for c,w in C.items() if not any(t<c and z[0]>=w[0] for t,z in C.items())}
    lcd=lcm(*(v[0].denominator for v in C.values()))
    return C,lcd
def audit_exact(r,B,signed,k,b):
    d,A=specs(r,signed)
    raw=set()
    for i,a in enumerate(A):
        for j in range(max(0,(1001-a)//d+1),(b-a)//d+1):
            q=a+d*j
            if q not in L and all(q%p for p in small) and (not signed or q%5 in ((1,4) if not i else (2,3))):
                raw.add(q)
    stream=sorted(raw)
    assert stream and stream[-1]==b
    y=[q for j,q in enumerate(stream,1) if j>k or B%q==0]
    assert y and y[-1]==b
    den=prod(y[:-1])
    assert den<=B<den*b
    return min(k,len(stream)),Fraction(prod(q-1 for q in y[:-1]),den),len(stream)
# Check the refined residues for all p>5 through 5000 using first-return
# exact modular recurrences independent of the cutoff implementation.
sanity={'primeCount':0,'rankOdd':0,'rankTwoMod4':0,'rankZeroMod4':0,'split':0,'nonsplit':0}
for p in range(7,5001):
    if not prime(p):continue
    a,b=1,1
    for r in range(1,p+2):
        if a==0:break
        a,b=b,(a+b)%p
    else:raise AssertionError(p)
    sign=0 if p%5 in (1,4) else 1
    d,A=specs(r,'refined')
    assert sign<len(A) and p%d==A[sign],(p,r,d,A)
    sanity['primeCount']+=1
    sanity[('rankOdd','rankTwoMod4','rankZeroMod4')[(0 if r%2 else 1 if r%4 else 2)]]+=1
    sanity[('split','nonsplit')[sign]]+=1
assert sanity['primeCount']==666
answer={}
for label,sg in [('refined','refined')]:
    known=x['alternative']['signed']['adaptiveLargestUnverified']['probes']
    # Directed integer interval arithmetic with one denominator Q across
    # ranks. The upper and lower optimum may be at different allocations.
    Q=1<<64
    DP={0:(Q,Q,())};hist=[];D={}
    for r,B in RB:
        C,_=opts(r,B,sg);D[r]=C
        V={}
        for c,(x0,_,__) in C.items():
            v,m0=divmod(x0.numerator*Q,x0.denominator)
            V[c]=(v,v+int(bool(m0)))
        N={}
        for c,(lv,hv,w) in DP.items():
            for d,(lt,ht) in V.items():
                if c+d>known:continue
                ll=(lv*lt)//Q
                hh=(hv*ht+Q-1)//Q
                old=N.get(c+d)
                if old is None:
                    N[c+d]=(ll,hh,w+(d,))
                else:
                    v1,v2,s0=old
                    nn=max(v2,hh)
                    if ll>v1:
                        N[c+d]=(ll,nn,w+(d,))
                    elif nn>v2:
                        N[c+d]=(v1,nn,s0)
        DP=N
        hist.append([r,len(C),len(DP)])
    good=[(c,lv,z) for c,(lv,hv,z) in DP.items() if lv*upper.denominator>Q*upper.numerator]
    assert good
    cost,top,choices=min(good)
    assert cost<=known and sum(choices)==cost
    lo=[(c,hv) for c,(_,hv,_) in DP.items() if c<cost]
    assert all(v*upper.denominator<=Q*upper.numerator for _,v in lo)
    tested=0;p=Fraction(1);ROWS=[]
    for (r,B),c in zip(RB,choices):
        z,k,b=D[r][c]
        cnt,f,num=audit_exact(r,B,sg,k,b)
        assert cnt==c and f==z
        tested+=cnt;p*=f;ROWS.append([r,k,b,num,c,f.numerator.bit_length(),f.denominator.bit_length()])
    assert tested==cost and p>=Fraction(top,Q) and p>upper
    margin=p-upper
    answer[label]={'minimum' : cost,'previousGreedy': known,'oldAdmitted':x['oldAdmittedProbes'],
        'maxPrefixEachRank':64,'positiveMarginApprox':float(margin),
        'marginNumeratorSHA':bigh(margin.numerator),'marginDenominatorSHA':bigh(margin.denominator),
        'lowerCostsDoNotCross': all(v*upper.denominator<=Q*upper.numerator for _,v in lo),
        'rigorousDPBoundBits':64,
        'ranks':[dict(rank=r,testLimit=k,boundary=b,APcount=n,probes=c,numBits=u,denBits=v) for r,k,b,n,c,u,v in ROWS],
        'frontierHistory':hist,
        'completeReachableDirectedIntervalFrontierSHA':h(json.dumps(sorted((c,l,h) for c,(l,h,_) in DP.items()),separators=(',',':')).encode())}
doc={'scope':'Exact numerical optimum for refined signed rank filters on the same 20 groups, exact known primes, each prefix limit 0..64; not a Lean or stock result, no Lean runtime claim.',
    'inputSHA':h(prev),'index':23869,'smallPrimeRankSanity':sanity,'alternative':answer}
print(json.dumps(doc,indent=2,sort_keys=True))
print('numeric replay seconds',round(time.monotonic()-T,4),'peak KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,file=__import__('sys').stderr)
