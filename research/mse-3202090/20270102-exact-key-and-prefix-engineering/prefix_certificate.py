#!/usr/bin/env python3
"""Compact ordinary witnesses for the already proven j<2944 prefix.
Every exclusion is checked independently here and will be rechecked by Lean.
"""
from collections import Counter
from functools import cache
from pathlib import Path
import gzip,hashlib,json,math,re,tarfile,time

start=time.monotonic(); old=Path('../deeper-0101-grid-survey')
source=old/'official-stock-feasibility/normalized-finite-witnesses.v2.json.gz'
assert hashlib.sha256(source.read_bytes()).hexdigest()=='e730c011cac2651df826255f640edac436a61387b793ab5d8164b6d082be7102'
data=json.loads(gzip.decompress(source.read_bytes()))
mods=data['moduli']; assert len(mods)==544
payload_counter=Counter()
def words(p):
 x=int(p['encoded11'],16);o=[];i=0
 while i<p['words11']:
  k=(x>>(11*i))%2048;i+=1
  if k==2:o.append(65536+data['divisors'][(x>>(11*i))%2048]);i+=1
  elif k<2:o.append(k)
  else:o.append(2+3*mods[(k-3)//3]+(k-3)%3)
 return o
for ps in data['phase'].values():
 for p in ps:payload_counter.update(words(p))
rank=sorted(payload_counter,key=lambda t:(-payload_counter[t],t)); assert len(rank)==2066
ranked=frozenset(rank)
# Parse standard prior phase exclusions and every independent exception key.
archive=old/'prime-phase-final/full-local-840-reproduction.tar.gz'
assert hashlib.sha256(archive.read_bytes()).hexdigest()=='f8c03dae72d375e5df86539a3c02e5289a9b6a664b49c20610ab858a16a3081d'
extras={}; special=set(); screen_base=None; phase_class={104:'simple'}
with tarfile.open(archive,'r|gz') as tar:
 for m in tar:
  a=re.search(r'/((?:Group|Greedy|Prime|Mid|Next|Last|Multi)Cover(\d+)|TailPacket\d\d|NextMemoCover250|CoarsePackedData)\.lean$',m.name)
  if not a:continue
  s=tar.extractfile(m).read().decode()
  if a[1]=='CoarsePackedData':
   r=re.search(r'^def atlas : List CheckedCache := \[(.*)\]$',s,re.M)
   screen_base=list(map(int,re.findall(r'packed(\d+)',r[1])));assert len(screen_base)==24
  elif a[1].startswith('TailPacket'):
   for q,e,_ in re.findall(r'⟨(\d+),(\d+),(\d+),#\[',s):special.add((int(q),int(e)))
  else:
   e=250 if a[1]=='NextMemoCover250' else int(a[2]);r=re.search(r'^def extras : List Nat := \[([^\]]*)\]',s,re.M)
   extras[e]=[int(v) for v in r[1].split(',') if v.strip()] if r else []
   phase_class[e]='simple' if a[1].startswith('Multi') else 'group' if a[1].startswith(('Group','Greedy')) else 'full'
assert len(phase_class)==120 and len(special)==1024 and screen_base
assert sum(len(v) for v in extras.values())==2258
prime=[]; factors=0; bitmap=0
for j in range(2944):
 q=25+24*j
 d=next((a for a in range(2,math.isqrt(q)+1) if q%a==0),0)
 if d: assert 1<d<q and q%d==0
 else:
  assert all(q%a for a in range(2,math.isqrt(q)+1))
  prime.append(j);bitmap|=1<<j
 factors|=d<<(9*j)
assert factors.bit_length()<=9*2944
@cache
def image(l):return {(a*a*a-a)%l for a in range(l)}
@cache
def cycle(l,D,q):
 v=pow(q,D,l); return next((h for h in (1,2,3) if pow(v,h,l)==1),0)

def miss(q,D,e,l,h):
 v=pow(q,D,l); x=pow(q,e,l); im=image(l)
 for _ in range(h):
  if (x-q)%l in im:return False
  x=x*v%l
 return True

def symbol(q,D,e,l):
 h=cycle(l,D,q%l)
 return None if not h or not miss(q,D,e,l,h) else 2+3*l+h-1

# Prefer already-available high-frequency symbols, then shortest period and modulus.
search_moduli=list(dict.fromkeys((t-2)//3 for t in rank if 2<=t<65536))
summary=Counter(); pure={}; unresolved=[]; chosen=set()
for e in sorted(phase_class):
 row=[]; flt=screen_base+extras.get(e,[])
 for j in prime:
  q=25+24*j
  if any(symbol(q,360,e,l) is not None for l in flt):continue
  summary['rows']+=1
  c=next((t for l in search_moduli if (t:=symbol(q,360,e,l)) in ranked),None)
  if c is not None:
   row.append((j,[c]));chosen.add(c);summary['direct']+=1;continue
  tokens=[0]; fail=False
  for b in range(7):
   k=e+360*b
   c=next((t for l in search_moduli if (t:=symbol(q,2520,k,l)) in ranked),None)
   if c is None and (q,k) in special:c=1;summary['special']+=1
   if c is None:unresolved.append((q,e,k));fail=True;continue
   tokens.append(c);chosen.add(c)
  if not fail:row.append((j,tokens));summary['refined']+=1
 pure[e]=row
# Independently recheck each selected multiplier using direct pow in every lift.
for e,rs in pure.items():
 for j,vs in rs:
  q=25+24*j
  phases=list(enumerate(vs[1:])) if vs[0]==0 else [(None,vs[0])]
  for b,s in phases:
   D=360 if b is None else 2520; k=e if b is None else e+360*b
   if s==1:assert (q,k) in special;continue
   l,h=divmod(s-2,3);h+=1
   assert pow(q,D*h,l)==1
   assert all((pow(q,k+D*i,l)-q)%l not in image(l) for i in range(h))
   summary['arithmetic_lifts']+=h
summary=dict(summary,primes=len(prime),prefix=2944,plain_witness_symbols=len(chosen),unresolved=unresolved,
    phases=len(pure),elapsed=time.monotonic()-start)
info=dict(summary=summary,primes=prime,primeWord=hex(bitmap),factorWord=hex(factors),phases=pure,extras=extras,phase_class=phase_class)
Path('prefix-compact-data.json').write_text(json.dumps(info,sort_keys=True)+'\n')
print(json.dumps(summary,sort_keys=True))
