from collections import Counter
from hashlib import sha256
from math import gcd,isqrt
from pathlib import Path
import json,os,resource
os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(100*1024**2,100*1024**2))
resource.setrlimit(resource.RLIMIT_CPU,(5,5))
d=Path(__file__).resolve().parent
route=(d/'h2-route-4501-31504-v1.bin').read_bytes()
assert sha256(route).hexdigest()=='276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4'
lo,hi=4501,31504;top=hi+1
is_p=bytearray(b'\1')*(top+1);is_p[:2]=b'\0\0'
for p in range(2,isqrt(top)+1):
 if is_p[p]:is_p[p*p::p]=b'\0'*(1+(top-p*p)//p)
qs=[q for q in range(13,top+1) if is_p[q]]
assert qs==[q for q in range(13,top+1) if all(q%i for i in range(2,isqrt(q)+1))]
F=[0,1]
for i in range(2,103):F.append(F[-1]+F[-2])
assert F[102] < 2**70
assert all(F[i]<=2**(7*i//10) for i in range(1,101))
assert 8*F[5]==5*F[6] and 8*F[6]<13*F[5]
# f(t)=1+1/t is decreasing. Verify f(13/8)>=8/5 and f(8/5)<=13/8.
assert 5*(13+8)>=8*13 and 8*(8+5)<=13*8
assert 5*16-13*6==2 and 5*8-5*6==10
tables={name:[] for name in ('prime_prev','prime_next','double_prev','double_next')}
for q in qs:
 for k in (1,2):
  m=k*q;b=2*q-2;c=(7*m//10)//4
  assert b+1>=25>=2**4 and 5*c<=b
  # q odd >=13; p=2,3,5 have ranks 3,4,5 and cannot divide F_m.
  assert all(F[gcd(m,j)]==1 for j in [3,4,5])
  cand=[(m-1,'prev')]+([(m,'next')] if (m+1)%3==0 else [])
  for n,side in cand:
   if not lo<=n<=hi:continue
   w=route[n-lo];kind='baseline' if w<2 else 'dyadic' if w<34 else 'wheel' if w<255 else 'residual'
   tables[('prime_' if k==1 else 'double_')+side].append([n,q,kind])
ids=[r[0] for z in tables.values() for r in z]
assert len(set(ids))==len(ids)
assert len(tables['double_prev'])==1503 and len(tables['double_next'])==745
disp={a:dict(count=len(z),by_previous_route=dict(sorted(Counter(r[2] for r in z).items())),sha256=sha256(json.dumps(z,separators=(',',':')).encode()).hexdigest()) for a,z in tables.items()}
r={'counts':disp,'total':len(ids),'scope':'paper infinite prime-index and double-prime families; exact finite census; not new Lean-certified H2 rows','exact_margin_vs_next':'5/6-13/16=1/48'}
dout=d/'h2-prime-and-double-family-coverage.table.json'
blob=json.dumps(tables,separators=(',',':')).encode()
assert dout.read_bytes()==blob
r['tableSha256']=sha256(blob).hexdigest()
r['splitWindowCounts']=[[a,b,sum(a<=n<=b for n in ids)] for a,b in [(4501,4660),(4661,13608),(13609,22556),(22557,31504)]]
r['previousDyadic']=sum(x['by_previous_route'].get('dyadic',0) for x in disp.values())
assert r['previousDyadic']==1712 and r['total']==6418
print(json.dumps(r,sort_keys=True))
