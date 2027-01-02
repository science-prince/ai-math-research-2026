#!/usr/bin/env python3
"""Exact candidate layout audit, not a Lean statement or stock verdict."""
from pathlib import Path
from collections import Counter
import gzip,hashlib,json,math,re,time
start=time.monotonic(); old=Path('../deeper-0101-grid-survey'); J=2944; W=8554514; mask=(1<<W)-1
A=json.loads(Path('prefix-compact-data.json').read_text()); data=json.loads(gzip.decompress((old/'official-stock-feasibility/normalized-finite-witnesses.v2.json.gz').read_bytes()))
B={int(k):v for k,v in json.loads(Path('selected-seed-rows.json').read_text()).items()}
root=old/'coarse-whole/CoarsePackedData.lean'
base={int(l):int(g) for k,l,g in re.findall(r'^def packed(\d+) : CheckedCache := ⟨(\d+),(\d+),',root.read_text(),re.M) if k==l}
allmods={l for rs in B.values() for l,*_ in rs}
prime=bytearray(b'\x01')*14332;prime[:2]=b'\x00'*2
for a in range(2,math.isqrt(14331)+1):
 if prime[a]:prime[a*a:14332:a]=bytes(len(prime[a*a:14332:a]))
ps=[l for l in range(5,14332) if prime[l]]
baseA=re.search(r'^def smallSeeds .*? := \[(.*?)\]$',(old/'coarse-whole/CoarseInputs.lean').read_text(),re.M)[1]
small=list(map(int,re.findall(r'⟨(\d+),',baseA)))
group=list(map(int,(old/'group120/factor-primes.tsv').read_text().split()))
assert group==[p for p in ps if p<=601]

def periodic(seed,l):
 if not seed:return 0
 k=J%l; w=l; n=W+k
 while w < n:
  seed|=seed<<w;w*=2
 return (seed>>k)&mask

def factor(l):return periodic(1<<((-25*pow(24,-1,l))%l),l)
SIMPLE=mask
for l in small:SIMPLE ^= SIMPLE&factor(l)
full=0; r=old/'prime-screen/full'
for i in range(17):full|=int.from_bytes((r/f'block{i}.bits').read_bytes(),'little')<<(i*524288)
full&=mask
assert full.bit_count()==1418179
CUTOFF=[199,601,997,1999,4093,8191]
keep={};cur=mask;last=0
for cap in CUTOFF:
 for l in ps:
  if last<l<=cap:cur^=cur&factor(l)
 keep[cap]=cur;last=cap
 pcount=cur.bit_count(); print('sieve',cap,pcount, 'nonprimes left',pcount-full.bit_count(),flush=True)
assert (full&keep[CUTOFF[-1]])==full
cache={}; images={}
for l in sorted(allmods):
 g=base[l] if l in base else next(i for i in range(2,l) if len({pow(i,k,l) for k in range(l-1)})==l-1)
 P=[pow(g,k,l) for k in range(l-1)]; inv=pow(24,-1,l); assert len(set(P))==l-1
 cache[l]=[P,[(l-1)//math.gcd(360*h,l-1) for h in (1,2,3)],inv]

def tape_to_rows(ps):
 out=[]
 for p in ps:out.extend(p['keys'])
 return out

def bitset(keys):
 b=bytearray((W+7)//8)
 for j in keys:b[j//8]|=1<<(j%8)
 return int.from_bytes(b,'little')

stats={c:Counter() for c in CUTOFF}; rows={}
for e,raw in sorted(B.items()):
 bad=0
 for l,*ms in raw:
  P,steps,inv=cache[l]; bitpat=0
  for wh,st in zip(ms,steps):
   while wh:
    u=wh&-wh; wh-=u; q=P[(u.bit_length()-1)*st]
    bitpat|=1<<(((q-25)*inv)%l)
  bad|=periodic(bitpat,l)
 ch=A['phase_class'][str(e)]; oldkeep=SIMPLE if ch=='simple' else keep[601] if ch=='group' else full
 keys=tape_to_rows(data['phase'][str(e)])
 oldbit=bitset(keys); live=mask^bad
 exact=oldkeep&live
 assert exact==oldbit,(e,ch,exact.bit_count(),len(keys),(exact^oldbit).bit_count())
 row={}
 for c,k in keep.items():
  b=k&live; added=b&~oldbit; removed=oldbit&~b
  assert (added&full)==0 and (removed&full)==0
  total=b.bit_count();na=added.bit_count();nr=removed.bit_count()
  stats[c].update(total=total,added=na,removed=nr);stats[c]['worst']=max(stats[c]['worst'],total)
  row[c]=[total,na,nr]
 rows[e]=row
summary={'coverage':'External exact reproduction of all 284609 old rows and measured composite-only diffs, not Lean or stock acceptance.',
 'full_sieve_primes':full.bit_count(),'primes_per_cutoff':{c:k.bit_count() for c,k in keep.items()},
 'total':stats,'by_phase':rows,'elapsed':time.monotonic()-start}
Path('cutoff-performance.summary.json').write_text(json.dumps(summary,sort_keys=True)+'\n');print(json.dumps({k:v for k,v in summary.items() if k!='by_phase'},sort_keys=True))
