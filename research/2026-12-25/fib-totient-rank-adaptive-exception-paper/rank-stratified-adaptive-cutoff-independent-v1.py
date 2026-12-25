"""Independent exact eight-case audit: linear Fibonacci, full divisor LCMs, CRT streams."""
from hashlib import sha256
from heapq import heappop,heappush
from math import gcd,isqrt,lcm,prod
from pathlib import Path
import json,os,resource,sys
os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(95*2**20,)*2);resource.setrlimit(resource.RLIMIT_CPU,(5,5))
sys.set_int_max_str_digits(0)
p=Path(__file__).resolve().parent
input_sha='e968dd4151ce69a0480a7fd4c69d2f7e5c6136473b8e3a5f957d77747f028e37'
raw=(p/'h2-adaptive-minimum-cutoff-exact.table.json').read_bytes();assert sha256(raw).hexdigest()==input_sha
I={r[0]:r for r in json.loads(raw)};assert len(I)==454
B={6223:1001,7370:1001,11570:256001,14209:8001,14791:32001,23869:64001,29204:256001,29347:64001}
expect={6223:(205,207,16),7370:(276,282,36),11570:(373,380,3302),14209:(500,508,670),14791:(482,487,746),23869:(793,807,4960),29204:(891,899,6946),29347:(911,922,1656)}
W=30030
MAX=max(B.values()); prime=bytearray(b'\x01')*(MAX+1);prime[:2]=b'\0\0'
for q in range(2,isqrt(MAX)+1):
    if prime[q]: prime[q*q::q]=b'\0'*(1+(MAX-q*q)//q)
ps=[q for q in range(2,MAX+1) if prime[q]]

def ptest(x):
    if x<=MAX:return bool(prime[x])
    return x>1 and all(x%d for d in range(2,isqrt(x)+1))

def ds(m):
    A=[];T=[]
    for d in range(1,isqrt(m)+1):
        if m%d==0:
            A.append(d)
            if d*d!=m:T.append(m//d)
    return A+T[::-1]

need=set()
for n in B:
    need.update(ds(I[n][2]));need.update((n,n+1))
F={};a,b=0,1
for j in range(max(need)+1):
    if j in need:F[j]=a
    a,b=b,a+b
assert set(F)==need

def candidates(r,low):
    """Independent merge of generalized CRT classes mod lcm(20,2r)."""
    delta=lcm(20,2*r);g=gcd(20,2*r);Q=(2*r)//g
    H=[]
    for a in (1,3,7,9,11,13,17,19):
        chi=1 if a%5 in (1,4) else -1
        z=chi if a%4==1 else chi+r
        if (z-a)%g:continue
        j=((z-a)//g*pow(20//g,-1,Q))%Q if Q>1 else 0
        anchor=(a+20*j)%delta
        assert anchor%20==a and (anchor-z)%(2*r)==0
        first=anchor+(1+(low-anchor)//delta)*delta
        assert first>low and first-delta<=low
        heappush(H,(first,a))
    assert H, r
    prev=low
    while True:
        x,a=heappop(H);heappush(H,(x+delta,a));assert x>prev;prev=x
        if gcd(x,W)==1:yield x

def direct_first(r,low,hi):
    """Independent comparison with the original two unsigned progression scan."""
    stride=lcm(2,r);A=[]
    for j in range(max(1,(low-1)//stride),hi//stride+2):
        for x in (stride*j-1,stride*j+1):
            if not (low<x<=hi) or gcd(x,W)!=1:continue
            chi=1 if x%5 in (1,4) else -1
            if (x-chi)%r==0 and ((((x-chi)//2)%r==0)==(x%4==1)):A.append(x)
    return A

def proxy(m,cut,rs):
    return sum(2*(cut//((4 if m%2 else (2 if r%2 else 1))*r)+1) for r in rs)

def cover(r,m,low,cut,C):
    s=(4 if m%2 else (2 if r%2 else 1))*r
    anchors=(1,2*r-1 if m%2 else s-1)
    D=1; cells=0;live=0
    for a in anchors:
        start=a+(1+(low-a)//s)*s
        assert start>low and start-s<=low
        for q in range(start,cut+1,s):
            cells+=1
            if gcd(q,W)!=1:continue
            live+=1;a0=q
            if m%2:assert a0%4==1
            assert (a0-1)%r==0 or (a0+1)%r==0
            D=(D*a0)%C
    assert gcd(C,D)==1
    return [r,cells,live,sha256(str(D).encode()).hexdigest()]

res=[]
for n,cut in sorted(B.items()):
    _,old,m,L,U,R=I[n];h=2*n+1-m
    assert 1001<=cut<=old and m in (n,n+1)
    f,g=F[m],F[h]
    assert L==sorted(set(L)) and U==sorted(set(U))
    assert all(ptest(q) and f%q==0 for q in L) and all(ptest(q) and g%q==0 for q in U)
    C=f; removed=1; valuations=[]
    for q in L:
        multiplicity=0
        while C%q==0:C//=q;removed*=q;multiplicity+=1
        assert 1<=multiplicity<=64;valuations.append([q,multiplicity])
    assert C*removed==f and all(C%q for q in L)
    # This independent prime sieve is in addition to checking actual wheel products.
    front_ct=sum(q<=cut for q in ps)
    assert all(C%q for q in ps if q<=cut)
    assert gcd(C,lcm(*range(1,1002)))==1
    D=ds(m);live=[r for r in D if gcd(C,F[r])>1]
    minima=[r for r in live if all(r%z for z in live if z<r)]
    assert R==minima and all(any(r%s==0 for s in minima) for r in live)
    cover_rows=[cover(r,m,1001,cut,C) for r in minima]
    parts=[];num=prod(q-1 for q in L);den=prod(L);selected=0;visited=0
    for r in D:
        d=ds(r); f_r=F[r];M=lcm(*(F[q] for q in d if q<r))
        assert f_r%M==0
        Q=f_r//M;G=gcd(C,Q)
        if G==1:continue
        assert r>2
        if G<=10**10 and ptest(G):
            assert G>cut
            A,T,count,v=G-1,G,1,0
            st={'rank':r,'kind':'exact-trial-prime','prime':G,'bound':str(G),'accepted':1,'visited':0}
        elif G<=cut:
            A,T,count,v=1,1,0,0
            st={'rank':r,'kind':'no-prime-above-cutoff','bound':str(G),'accepted':0,'visited':0}
        else:
            A=T=1;X=[]
            for y in candidates(r,cut):
                X.append(y)
                if T*y>G:break
                A*=y-1;T*=y
            assert T<=G<T*y
            assert X==direct_first(r,cut,y)
            count=len(X)-1;v=len(X)
            st={'rank':r,'kind':'gcd-primitive-LCM-budget','bound':str(G),'accepted':count,'visited':v,
                'firstExcluded':y,'candidatePrefixSHA256':sha256(json.dumps(X,separators=(',',':')).encode()).hexdigest(),
                'selectedNumeratorSHA256':sha256(str(A).encode()).hexdigest(),
                'selectedDenominatorSHA256':sha256(str(T).encode()).hexdigest()}
        num*=A;den*=T;selected+=count;visited+=v;parts.append(st)
    un=prod(q-1 for q in U);ud=prod(U)
    aa,bb=(1618033,1000000) if m==n+1 else (1000000,1618034)
    assert aa*g<=bb*f
    left,right=aa*num*ud,bb*un*den
    assert left>right and f*num*ud>g*un*den
    expected=expect[n];assert (selected,visited,proxy(m,cut,R))==expected
    res.append({'n':n,'lowerEndpoint':m,'upperEndpoint':h,'oldCutoff':old,'newSmallerCutoff':cut,
        'oldCutoffAPProxy':proxy(m,old,R),'newCutoffAPProxy':proxy(m,cut,R),'actualNewBeforeWheelCells':sum(x[1] for x in cover_rows),
        'actualNewWheelCells':sum(x[2] for x in cover_rows),'independentSievePrimeDivisibilityChecks':front_ct,
        'knownLowerPrimeValuations':valuations,'knownUpperPrimes':U,
        'knownLowerPrimesAboveNewCut':sum(q>cut for q in L),'knownUpperPrimesAboveNewCut':sum(q>cut for q in U),
        'selectedEulerFactors':selected,'signedStreamCellsVisited':visited,'cutoffGcdChecks':cover_rows,
        'rankCapRecords':parts,'exactCheaperComparisonMargin':str(left-right),
        'actualFibonacciComparisonMarginBitLength':(f*num*ud-g*un*den).bit_length()})
result={'scope':'independent offline exact arithmetic and paper certificates only; not Lean, stock, or new solved cases',
    'inputSHA256':input_sha,'cases':len(res),'rows':res,
    'oldAPProxyTotal':sum(r['oldCutoffAPProxy'] for r in res),'newAPProxyTotal':sum(r['newCutoffAPProxy'] for r in res),
    'signedStreamCellsTotal':sum(r['signedStreamCellsVisited'] for r in res)}
print(json.dumps(result,sort_keys=True,separators=(',',':')))
