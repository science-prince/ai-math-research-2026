"""Independent exact integer replay of one catalog-contiguous frozen segment; no Lean or network."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from math import gcd, isqrt, prod
from fractions import Fraction
import argparse, ast, json, os, re, resource

os.nice(19)
if hasattr(os, "sched_getaffinity"):
    os.sched_setaffinity(0, {max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS, (100 * 2**20,) * 2)
resource.setrlimit(resource.RLIMIT_CPU, (5, 5))
P = Path(__file__).resolve().parent
A=argparse.ArgumentParser()
A.add_argument("--lo",type=int,required=True)
A.add_argument("--ledger",required=True)
A.add_argument("--ledger-sha",required=True)
arg=A.parse_args()
assert re.fullmatch(r"h2-verified-prefix-ledger-[1-9][0-9]*(?:-with-18151(?:-and-30428(?:-and-31310)?)?)?\.actual\.json",arg.ledger)
assert re.fullmatch(r"[a-f0-9]{64}",arg.ledger_sha)
LO = arg.lo
S = "h2-cached-segments-v79"
dig = lambda b: sha256(b).hexdigest()
def exact(f, pin):
    q=P/f
    assert not q.is_symlink()
    b=q.read_bytes()
    assert dig(b) == pin, f
    return b

LS=arg.ledger_sha
manifest = json.loads(exact(S + "/MANIFEST.json", "f1eed047b9fcc4dd66dad522ab2e7478eaf06d804a2c92397d89118c34130d23"))
assert manifest["range"]==[7733,31504] and len(manifest["segments"])==47
cat = next(s for s in manifest["segments"] if s["range"][0] == LO)
_,HI=cat["range"]
name,sz,SH=cat["source"]
assert name==f"WiderH2Segment{LO}.lean"
source = exact(f"{S}/{name}", SH).decode()
ledger = json.loads(exact(arg.ledger, LS))
assert ledger["total"] == LO-4501 and ledger["range"] == [4501, LO - 1] and ledger["registeredH2Total"] == 27004
start = 4501
for e in ledger["evidence"]:
    a, b = e["interval"]
    assert a == start and e["count"] == b - a + 1
    start = b + 1
assert start == LO and len(source.encode())==sz
table = {t[0]: t for t in json.loads(exact("h2-adaptive-minimum-cutoff-exact.table.json", "e968dd4151ce69a0480a7fd4c69d2f7e5c6136473b8e3a5f957d77747f028e37"))}
route = exact("h2-route-4501-31504-v1.bin", "276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4")
assert len(route) == 27004
words = [(int(k), int(v)) for k, v in re.findall(r"^private def word(\d+) : Nat := (\d+)$", source, re.M)]
assert [k for k, _ in words] == list(range(LO, HI+1, 32))
got = b"".join(v.to_bytes(min(32,HI-k+1), "little") for k,v in words)
expect = bytes(255 if v >= 66 else v for v in route[LO-4501:HI-4500])
assert got == expect and dig(got) == cat["routePayloadSHA256"]
markers = [n for n, v in enumerate(got, LO) if v == 255]
assert markers == sum(cat["markerGroups"], [])
stated = {}
for a,b,c,dl,du in re.findall(r"⟨(\d+),(\d+),(true|false),(\[[^\]]*\]),(\[[^\]]*\])⟩", source):
    n=int(a)
    assert n not in stated
    stated[n] = (int(b), c == "true", ast.literal_eval(dl), ast.literal_eval(du))
assert list(stated) == markers
assert f"theorem covered : Claim {LO} {HI}" in source

F=[0,1]
while len(F) <= HI+1:
    F.append(F[-1]+F[-2])
Bmax=max([1001]+[v[0] for v in stated.values()])
sieve=bytearray(b"\1")*(Bmax+1)
sieve[:2]=bytes(2)
for p in range(2,isqrt(Bmax)+1):
    if sieve[p]:
        sieve[p*p::p]=bytes((Bmax-p*p)//p+1)
primes=[p for p in range(2,Bmax+1) if sieve[p]]
small=[p for p in primes if p<=1001]
def front(n,B):
    return [p for p in (small if B==1001 else primes) if p<=B and F[n]%p==0]
S1001={1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21,22,24,26,27,28,30,36,42,44,88}
for r in S1001:
    z=F[r]
    for p in small:
        while z%p==0:
            z//=p
    assert z==1
def divs(n):
    out=set()
    for d in range(1,isqrt(n)+1):
        if n%d==0:
            out.update([d,n//d])
    return sorted(out)
def minimal(ds):
    return [r for r in ds if not any(q<r and r%q==0 for q in ds)]
def anchors(n,r):
    s=(4 if n%2 else (2 if r%2 else 1))*r
    return s,(1,2*r-1 if n%2 else s-1)
def before(a,s,x):
    return max(0, (x-a)//s+1)
def ap_count(n,r,W,x):
    s,aa=anchors(n,r)
    t=W//gcd(s,W)
    return sum(before(u,s*t,x)-before(u,s*t,1001)
               for a in aa for j in range(t) if gcd(u:=a+s*j,W)==1)
def cap(n,b):
    return (100*(7*n//10))//(((b+1)**100).bit_length()-1)
def oracle(n,forward,L,U):
    m,t=(n+1,n) if forward else (n,n+1)
    hi,lo=(1000000,1618033) if forward else (1618034,1000000)
    x=prod(q-1 for q in U)*prod(L)
    y=prod(q-1 for q in L)*prod(U)
    assert lo*F[t] <= hi*F[m]
    return m,t,hi*x,lo*y,x,y
records=[]
residual_probes=0
for n,v in enumerate(got,LO):
    if v==255:
        B,direction,L,U=stated[n]
        _,B0,m0,L0,U0,dr=table[n]
        assert (B,L,U)==(B0,L0,U0) and direction==(m0==n+1) and B>=1001 and B%4==1
        m,t,H,A,x,y=oracle(n,direction,L,U)
        assert m==m0 and L==front(m,B) and set(U)<=set(front(t,B))
        assert len(L)==len(set(L)) and len(U)==len(set(U))
        c=F[m]
        for q in L:
            for _ in range(64):
                if c%q: break
                c//=q
        assert all(c%q!=0 for q in small)
        ds=minimal([r for r in divs(m) if gcd(c,F[r])>1])
        assert ds==dr
        cells=0
        for r in ds:
            step,offs=anchors(m,r)
            for a in offs:
                for j in range(before(a,step,1001),before(a,step,B)):
                    u=a+step*j
                    if gcd(u,30030)==1:
                        assert gcd(c,u)==1
                        cells+=1
        residual_probes+=cells
        d=4 if m%2 else 2
        C=cap(m,B)
        left,right=(B+d*C)*H**d,B*A**d
        assert F[m]<(B+1)**(C+1)
        assert (B+d*C)*(F[t]*x)**d<B*(F[m]*y)**d
        records.append((n,v,m,B,C,ds,cells,left,right))
    else:
        direction=(v==0) if v<2 else (v%2==0)
        m,t=(n+1,n) if direction else (n,n+1)
        m,t,H,A,x,y=oracle(n,direction,front(m,1001),front(t,1001))
        C=cap(m,1001)
        assert F[m]<1002**(C+1)
        if v<2:
            d=4 if m%2 else 2
            left,right=(1001+d*C)*H**d,1001*A**d
            assert (1001+d*C)*(F[t]*x)**d<1001*(F[m]*y)**d
            records.append((n,v,m,1001,C,[],0,left,right))
        else:
            z=v-2
            W=[1,30,210,2310,30030][z//32]
            k=z%32//2+1
            ds=[r for r in divs(m) if r not in S1001]
            md=minimal(ds)
            budget=C
            for j in range(1,k+1):
                bound=1001<<j
                by={r:ap_count(m,r,W,bound) for r in ds}
                b=min(C,sum(min(cap(r,1001),by[r]) for r in ds),sum(by[r] for r in md))
                budget+=b*(1<<(k-j))
            Q=1001<<k
            left,right=Q*H+budget*A,Q*A
            assert Q*F[t]*x+budget*F[m]*y<Q*F[m]*y
            records.append((n,v,m,W,C,ds,budget,left,right))
assert all(left<right for *_,left,right in records) and len(records)==HI-LO+1
weakest=min((Fraction(right-left,right),n) for n,*_,left,right in records)
raw=(json.dumps(records,separators=(",",":"))+"\n").encode()
print(json.dumps({"scope":"independent exact integer arithmetic replay; no Lean or stock", "sourceSHA256":SH,
 "priorLedgerSHA256":LS,"range":[LO,HI],"cases":len(records),"words":len(words),
 "routePayloadSHA256":dig(got),"routeKinds":dict(Counter("basic" if v<2 else "unwheeled" if v<34 else "wheeled" if v<66 else "residual" for v in got)),
 "residualRows":markers,"residualCoprimeProbes":residual_probes,"minimumRelativeGap":[weakest[1],weakest[0].numerator,weakest[0].denominator],
 "arithmeticRecordsSHA256":dig(raw)},sort_keys=True))
