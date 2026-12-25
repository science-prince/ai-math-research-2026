from collections import Counter
from fractions import Fraction as Qr
from hashlib import sha256
from math import isqrt,prod
from pathlib import Path
import argparse, base64, json
parser=argparse.ArgumentParser()
parser.add_argument('--route',type=Path,required=True,help='Frozen V1 route binary or .b64 (no network).')
parser.add_argument('--write-table',type=Path)
parser.add_argument('--write-indicator',type=Path)
args=parser.parse_args()
first,last=4501,31504
klo,khi=3,24
thresholds=(29,37,47,67,97,151,223,337,499,751,1103,1657)
# Independent table: do not import the first implementation's sieve or prime-rank support.
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
primes=tuple(n for n in range(2,100) if prime(n))
def fib_prefix(top):
    a,b=0,1
    for i in range(top+1):
        yield i,a
        a,b=b,a+b
F=dict(fib_prefix(102))
rank={p:next((j for j in range(1,29) if F[j]%p==0),None) for p in primes}
rank={p:j for p,j in rank.items() if j is not None}
assert all(prime(p) and 2<=j<=28 and F[j]%p==0 for p,j in rank.items())
assert F[102] <= 2**70 and all(F[j] <= 2**(7*j//10) for j in range(1,101))
def distinct_factor(n):
    N=n; xs=[]; v=[]; p=2
    while p*p<=n:
        if n%p==0:
            e=0
            while n%p==0:
                n//=p; e+=1
            xs.append(p);v.append(p**e)
        p+=1
    if n>1:xs.append(n);v.append(n)
    assert prod(v)==N and len(xs)==len(set(xs)) and all(map(prime,xs))
    return xs
def ratio(ps):
    return Qr(prod(p-1 for p in ps),prod(ps))
old={k:ratio(distinct_factor(F[k])) for k in range(klo,khi+1)}
C={(k,T):(7*k*T+79)//80 for k in old for T in thresholds}
harmonic={}; h=0; cuts=set(C.values())
for i in range(1,max(cuts)+1):
    h+=Qr(1,i)
    if i in cuts: harmonic[i]=h
low={(k,T):old[k]*(1-Qr(2,2*T-1)*(harmonic[c]+1)) for (k,T),c in C.items()}
isprime=[prime(i) for i in range(last+2)]
direction={}; marks=[]; data=[]; low_margin=None
for n,fn in fib_prefix(last+1):
    if n>=first+1:
        s=n-1; fprev,fs=prev
        # m=s+1 wins [compare its predecessor]; or m=s wins [compare its successor].
        assert 8*fs <= 5*fn and 8*fn <= 13*fs
        for m,fm,fother,kind in ((s+1,fn,fs,'prev'),(s,fs,fn,'next')):
            for k in old:
                if m%k or m//k<29 or not isprime[m//k]: continue
                p=m//k; T=max(i for i in thresholds if i<=p)
                ni=m-1 if kind=='prev' else m+1
                ps=tuple(p0 for p0,i in sorted(rank.items()) if ni%i==0)
                assert all(fother%p0==0 for p0 in ps)
                U=ratio(ps)
                M=low[k,T] - U*(Qr(5,8) if kind=='prev' else Qr(13,8))
                if M<=0: continue
                assert low[k,T]*fm > U*fother > 0
                assert s not in direction
                direction[s]=(k,kind)
                data.append([s,k,p,T,kind,list(ps)])
                if low_margin is None or M<low_margin[0]:low_margin=(M,s)
    if n>=1:
        assert fn <= 2**(7*n//10)
    prev=(prev[1] if n else 0,fn)
old_ns=set()
for k in (1,2):
    for q in range(13,(last+1)//k+1):
        if not isprime[q]: continue
        m=k*q
        if first<=m-1<=last: old_ns.add(m-1)
        if m%3==2 and first<=m<=last: old_ns.add(m)
assert len(old_ns)==6418 and not set(direction)&old_ns
mark=''.join('1' if i in direction else '0' for i in range(first,last+1))
assert len(direction)==7407 and len(mark)==27004
route=args.route.read_bytes()
if args.route.suffix=='.b64': route=base64.b64decode(route)
assert len(route)==27004 and sha256(route).hexdigest()=='276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4'
classof=lambda x:'base' if x<2 else 'high' if x==255 else 'dyadic' if x<34 else 'wheel'
counts=Counter(classof(route[n-first]) for n in direction)
old_route_counts=Counter(classof(route[n-first]) for n in old_ns)
combined_counts=counts+old_route_counts
encoded=json.dumps(data,separators=(',',':')).encode()
out={'pairs':len(direction),'combinedUnique':len(direction)+len(old_ns),'newRouteCounts':counts,'oldRouteCounts':old_route_counts,
     'combinedRouteCounts':combined_counts,'rankPrimes':rank,'minimumMarginN':low_margin[1],
     'minimumMarginDigits':[len(str(low_margin[0].numerator)),len(str(low_margin[0].denominator))],
     'minimumMarginApproxForDisplay':float(low_margin[0]),'indicatorSHA':sha256(mark.encode()).hexdigest(),'tableSHA':sha256(encoded).hexdigest(),
     'coverFirst':data[0],'coverLast':data[-1], 'exactActualFibonacciRatioChecks':len(direction)}
assert out['indicatorSHA']=='f5fddb18cd670cfe198b5d34a66264ec617a073668f08617d3ba79b002572688'
assert out['tableSHA']=='00e96fc4fbfbd9063a8ec466a89d7d93394f6e03430d023c5d4a732fc6803cb5'
assert counts=={'base':4267,'dyadic':3140} and combined_counts=={'base':8973,'dyadic':4852}
if args.write_table:
    with args.write_table.open('xb') as f: f.write(encoded)
if args.write_indicator:
    with args.write_indicator.open('xb') as f: f.write(mark.encode())
print(json.dumps(out,sort_keys=True))
