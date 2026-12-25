"""Exact equivalence of cap operations, plus isolated Python CPU time and AP reuse counts."""
from functools import lru_cache
from hashlib import sha256
from math import gcd,isqrt,lcm
from pathlib import Path
from time import process_time_ns
import json,os,resource,statistics
os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(95*2**20,)*2);resource.setrlimit(resource.RLIMIT_CPU,(5,5))
p=Path(__file__).resolve().parent
input_sha='e968dd4151ce69a0480a7fd4c69d2f7e5c6136473b8e3a5f957d77747f028e37'
input_data=(p/'h2-adaptive-minimum-cutoff-exact.table.json').read_bytes();assert sha256(input_data).hexdigest()==input_sha
rs=json.loads(input_data);assert len(rs)==454
unsigned_sha='173f56c615d7d4c506b4d30582d1c1a8e131d4a5a93590f05e9db772a429a182'
unsigned_data=(p/'rank-stratified-adaptive-unsigned-screen-v1.raw.log').read_bytes();assert sha256(unsigned_data).hexdigest()==unsigned_sha
route=json.loads(unsigned_data)['table']
@lru_cache(maxsize=4096)
def F(n):
    if not n:return 0,1
    a,b=F(n//2);x,y=a*(2*b-a),a*a+b*b
    return (y,x+y) if n%2 else (x,y)
@lru_cache(maxsize=4096)
def divisors(m):
    return tuple(sorted({q for d in range(1,isqrt(m)+1) if m%d==0 for q in (d,m//d)}))
@lru_cache(maxsize=4096)
def Q(d):
    D=lcm(*(F(r)[0] for r in divisors(d) if r<d));q,rem=divmod(F(d)[0],D);assert rem==0
    return q

def strip(x,L):
    for p in L:
        count=0
        while x%p==0:x//=p;count+=1
        assert count<=64
    return x

work=[]
for n,_,m,L,*_ in rs:
    fm=F(m)[0];C=strip(fm,L)
    for d in divisors(m):
        q=Q(d);assert q>0 and fm%q==0
        work.append((n,d,C,q,L))

def gcd_caps():return [gcd(C,q) for _,_,C,q,_ in work]
def stripped_caps():return [strip(q,L) for _,_,_,q,L in work]

def clock(f):
    t=process_time_ns();xs=f(); dt=process_time_ns()-t
    return xs,round(dt/10**6,3)

paired=[]
for i in range(5):
    if i%2:
        S,st=clock(stripped_caps);G,gt=clock(gcd_caps)
    else:
        G,gt=clock(gcd_caps);S,st=clock(stripped_caps)
    assert G==S
    paired.append({'gcdMs':gt,'stripMs':st,'ordering':'strip,gcd' if i%2 else 'gcd,strip'})
H=sha256()
for (n,d,*_),v in zip(work,G):
    t=v.to_bytes((v.bit_length()+7)//8,'big')
    H.update(n.to_bytes(2,'big')+d.to_bytes(2,'big')+len(t).to_bytes(2,'big')+t)
assert H.hexdigest()=='6e8940b2bc6168852f61e067425c334ae7eaf99306ef3cb83303db0e6356ee08'
keys={};pfx={};total=0;requests=0
for _,__,B,*rest in route:
    for d,_,vis,end in rest[-1]:
        if not vis:continue
        s=lcm(2,d); k=(s,B,end); j=(s,B)
        if k in keys:assert keys[k]==vis
        keys[k]=vis;pfx[j]=max(pfx.get(j,0),vis)
        total+=vis;requests+=1
assert (len(G),G.count(1))==(8142,3005)
assert (total,sum(keys.values()),sum(pfx.values()),requests)==(298936,228694,216823,4397)
print(json.dumps({'scope':'exact cap equality and isolated Python operation timing only; no Lean/end-to-end speed claim',
 'inputSHA256':input_sha,'unsignedTableSHA256':unsigned_sha,'capacityPairs':len(G),'unitCaps':G.count(1),
 'exactCapTranscriptSHA256':H.hexdigest(),'isolatedMeasuredPairedCPUms':paired,'medianGcdCPUms':statistics.median(z['gcdMs'] for z in paired),
 'medianStripCPUms':statistics.median(z['stripMs'] for z in paired),
 'unsignedVisitsWithoutReuse':total,'unsignedVisitsExactStrideCutEndDeduplicated':sum(keys.values()),
 'unsignedVisitsIdealMaxPrefixSharing':sum(pfx.values()),'unsignedStreamRequests':requests,
 'unsignedExactStrideCutEndKeys':len(keys),'unsignedStrideCutKeys':len(pfx)},sort_keys=True))
