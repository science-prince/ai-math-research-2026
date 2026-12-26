"""Offline comparison of direct rank scans and a finite rank sweep. No compiler or network."""
from collections import Counter, defaultdict
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json, os, re, resource

os.nice(19)
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(100*1024**2,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(5,5))

root=Path(__file__).resolve().parent
def read(name,expect):
    b=(root/name).read_bytes()
    assert sha256(b).hexdigest()==expect,(name,sha256(b).hexdigest())
    return b
def packed(data):
    return json.dumps(data,sort_keys=True,separators=(',',':')).encode()
def new(name,data):
    target=root/name
    if target.exists():
        assert target.read_bytes()==data,name
    else:
        with target.open('xb') as f: f.write(data)

src=read('h2-next512-production-v39.verified.lean','97ea174196d5a5e5206e1d1ae85f7a61959491e593b9e90cdbda2f6b03642155').decode()
rows=[]
for k in range(14):
    a=src.index(f'private def rankPart{k} : List PrimeRankEntry := [')
    b=src.index(f'private theorem rankPart{k}_ok',a)
    rows.extend((int(p),int(r)) for p,r in re.findall(r'⟨(\d+),\s*\d+,\s*(\d+),\s*\[',src[a:b]))
assert len(rows)==168 and len(set(p for p,_ in rows))==168 and all(r>0 for _,r in rows)
groups=defaultdict(lambda:[1,1])
for p,r in rows:
    groups[r][0]*=p-1
    groups[r][1]*=p
assert len(groups)==151
first,last=4501,31505
# Direct evaluation on the canonical list, independently without buckets or rounded division.
reference=[]
for n in range(first,last+1):
    a=b=1
    for p,r in rows:
        if n%r==0:
            a*=p-1; b*=p
    reference.append([a,b])
reference_digest=sha256(packed(reference)).hexdigest()
sweep={}
for width in (8,16,32,64,128,256):
    ops=Counter()
    arr=[]
    for b in range(first,last+1,width):
        w=min(width,last-b+1); eps=[[1,1] for _ in range(w)]; ops['blocks']+=1
        for r,(a,d) in groups.items():
            lo=(b+r-1)//r; hi=(b+w-1)//r
            ops['rank_group_phases']+=1
            for q in range(lo,hi+1):
                offset=r*q-b
                assert 0<=offset<w
                eps[offset][0]*=a; eps[offset][1]*=d
                ops['weight_pair_updates']+=1
                ops['worst_binary_tree_levels']+=(w-1).bit_length()
        arr.extend(eps)
    assert arr==reference and sha256(packed(arr)).hexdigest()==reference_digest
    sweep[str(width)]=ops
assert sweep['32']['rank_group_phases']==127444 and sweep['32']['weight_pair_updates']==78625
assert sweep['32']['worst_binary_tree_levels']==393125

tab=read('h2-prime-and-double-family-coverage.table.json','d045634e583cc3791bf0d4db363d811c296fcc3487e6b0d0b5c2a73447725297')
table=json.loads(tab)
codes=bytearray(last-first)
labels=('prime_prev','prime_next','double_prev','double_next')
for j,label in enumerate(labels,1):
    for n,q,old in table[label]:
        assert first<=n<last and q>=13 and not codes[n-first]
        assert q>=2 and all(q%d for d in range(2,isqrt(q)+1))
        assert (n+1==q if j==1 else n==q and n%3==2 if j==2 else
                 n+1==2*q if j==3 else n==2*q and n%3==2)
        codes[n-first]=j
is_p=bytearray(b'\1')*(last+1)
is_p[:2]=b'\0\0'
for p in range(2,isqrt(last)+1):
    if is_p[p]:
        is_p[p*p::p]=b'\0'*(1+(last-p*p)//p)
def choices(n):
    return ([1] if is_p[n+1] else [])+([2] if is_p[n] and n%3==2 else [])+(
      [3] if (n+1)%2==0 and is_p[(n+1)//2] else [])+(
      [4] if n%2==0 and is_p[n//2] and n%3==2 else [])
for n,s in zip(range(first,last),codes):
    assert choices(n)==([s] if s else []),n
assert list(Counter(codes)[j] for j in range(1,5))==[2779,1391,1503,745]
assert sum(c!=0 for c in codes)==6418
v52=read('h2-prime-double-reflection-v52.draft.lean','d280ba24c5f0eb70d682f528841e65dd1a20281755925d4547c774b950d49c58').decode()
pilot=int(re.search(r'def pilotWord : Nat := (\d+)',v52)[1]).to_bytes(256,'little')
assert sha256(pilot).hexdigest()=='9a696b491a4337e7e248eebde24624a760117637e5faf7735712b4b3a2fc2861'
assert pilot==codes[6201-first:6457-first]
selector_sha=sha256(codes).hexdigest()
words=[]
for a in range(first,last,128):
    C=bytes(codes[a-first:min(last,a+128)-first]); v=int.from_bytes(C,'little')
    assert v.to_bytes(len(C),'little')==C
    words.append([a,len(C),str(v),sum(x!=0 for x in C),sha256(C).hexdigest()])
assert sum(b[1] for b in words)==27004 and sum(b[3] for b in words)==6418
data={'scope':'offline exact arithmetic tests and static selector only; no new Lean or stock verdict',
      'endpoints':[first,last],'groupedRankCount':len(groups),'entries':len(rows),
      'directProductTableSHA':reference_digest,'directDistinctRankModuloTests':len(reference)*len(groups),
      'directOriginalEntryModuloTests':len(reference)*len(rows),'sweepOperationProxy':sweep,
      'selectorSHA':selector_sha,'selectorCount':6418,
      'selectorRoutes':[Counter(codes)[j] for j in range(1,5)],
      'jointOfficialSplitBands':[[a,b,sum(c!=0 for c in codes[a-first:b-first+1])]
        for a,b in [(4501,4660),(4661,13608),(13609,22556),(22557,31504)]],
      'selectorWordWidth':128,'selectorWords':len(words),
      'selectorWordsSHA':sha256(packed(words)).hexdigest()}
new('h2-prime-double-selector-all-v54.bin',codes)
new('h2-prime-double-selector-all-v54.words.json',packed(words))
new('rank-front-sieve-exact-audit-v1.actual.json',packed(data)+b'\n')
print(json.dumps(data,indent=2,sort_keys=True))
