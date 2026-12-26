"""Exact preflight inputs only, with no compiler or stock verdict."""
from hashlib import sha256
from math import isqrt,prod
from pathlib import Path
import json, re,os,resource
os.nice(19)
os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(70*1024**2,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(5,5))
p=Path(__file__).resolve().parent
def get(name,expect):
    b=(p/name).read_bytes()
    assert sha256(b).hexdigest()==expect
    return b
src=get('h2-next512-adaptive-v61.draft.lean','75c0a06fca8250c77edbf6865f8115038d5530fb7053a4c6eb2204062c1e4808').decode()
table=json.loads(get('h2-adaptive-minimum-cutoff-exact.table.json','e968dd4151ce69a0480a7fd4c69d2f7e5c6136473b8e3a5f957d77747f028e37'))
route=get('h2-route-4501-31504-v1.bin','276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4')
rows=[t for t in table if 6197<=t[0]<=6708 and route[t[0]-4501]>=66]
assert [r[0] for r in rows]==[6223,6229,6236,6344,6391,6524,6644,6665]
for n,B,m,L,U,R in rows:
    q=f'⟨{n},{B},{"true" if m==n+1 else "false"},{L},{U}⟩'
    assert q in src
M=max(r[1] for r in rows)
q=bytearray(b'\1')*(M+1);q[:2]=b'\0\0'
for i in range(2,isqrt(M)+1):
    if q[i]:q[i*i::i]=b'\0'*(1+(M-i*i)//i)
primes=[i for i in range(2,M+1) if q[i]]
F=[0,1]
for k in range(2,6709):F.append(F[-1]+F[-2])
out=[]
for n,B,m,L,U,rs in rows:
    assert B%4==1 and 1001<=B and m in (n,n+1)
    k=2*n+1-m;assert (k,m)==(n,n+1) or (k,m)==(n+1,n)
    LS=[q for q in primes if q<=B and F[m]%q==0]
    US=[q for q in primes if q<=B and F[k]%q==0]
    assert LS==L and set(U)<=set(US) and len(U)==len(set(U))
    cap=100*(7*m//10)//(((B+1)**100).bit_length()-1)
    assert F[m] < (B+1)**(cap+1)
    a,b=(1618033,1000000) if m==n+1 else (1000000,1618034)
    assert a*F[k]<=b*F[m]
    hi=b*prod(q-1 for q in U)*prod(L);lo=a*prod(q-1 for q in L)*prod(U)
    d=4 if m%2 else 2
    gap=B*lo**d-(B+d*cap)*hi**d
    assert gap>0
    out.append([n,m,B,cap,len(L),len(U),len(US),len(rs),str(gap)])
print(json.dumps({'sourceSHA':'75c0a06fca8250c77edbf6865f8115038d5530fb7053a4c6eb2204062c1e4808','cases':out,'status':'Exact arithmetic corroboration only; no Lean or official verdict'},sort_keys=True))
