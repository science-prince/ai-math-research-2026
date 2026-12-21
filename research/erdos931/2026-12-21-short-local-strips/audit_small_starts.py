#!/usr/bin/env python3
"""Independent fixed-size prime incidence audit, not a substitute for no-height proof."""
from ast import literal_eval
from pathlib import Path
import re
from math import isqrt

bound=20000
maxpoint=2*bound+30
sieve=bytearray(b'\1')*(maxpoint+1)
sieve[:2]=b'\0\0'
for d in range(2,isqrt(maxpoint)+1):
    if sieve[d]:
        sieve[d*d::d]=b'\0'*((maxpoint-d*d)//d+1)
masks=[0]*(maxpoint+1)
i=0
for p in range(2,maxpoint+1):
    if sieve[p]:
        mask=1<<i
        for n in range(p,maxpoint+1,p):
            masks[n]|=mask
        i+=1
block={1:masks}
for n in range(2,11):
    block[n]=[v|w for v,w in zip(block[n-1],masks[n-1:])]

u={}
for line in Path('doubling.log').read_text().splitlines():
    m=re.match(r'([0-9]+) ([0-9]+) count .+ (\[.*\])$',line)
    if m:
        u[int(m[1]),int(m[2])]=literal_eval(m[3])
v={}
for line in Path('rank-two-fast.log').read_text().splitlines():
    m=re.match(r'([0-9]+) ([0-9]+) slope3/2 ([0-9]+) all classified ([0-9]+) H2 [0-9]+ (\[.*\]) outside the earlier doubling strip ',line)
    if m:
        v[int(m[1]),int(m[2])]=(int(m[3]),int(m[4]),literal_eval(m[5]))
assert len(u)==len(v)==36
checks=[0,0,0]
for k,l in u:
    d=[]; e=[]; h=[]; wc=0
    A,B=block[k],block[l]
    for a in range(1,bound+1):
        nlo=a+k
        nhi=2*a+2*k-1
        early=[p for p in range(a,a+k) if sieve[p]]
        h2=len(early)<2 or 2*(early[-1]-early[0])<l
        for b in range(max(nlo,2*a-48),nhi+1):
            checks[0]+=1
            if A[a]==B[b]:
                d.append((a,b,bool(early),h2))
        for b in range(max(nlo,(3*a-2*l+3)//2),min(nhi,(3*a+3*(k-1))//2)+1):
            checks[1]+=1
            if A[a]==B[b]:
                e.append((a,b))
        pp=early[0] if early else next((t//2 for t in range(a,a+k) if not t%2 and sieve[t//2]),None)
        if pp is None:
            continue
        # Every valid late interval contains a multiple of this explicit prime.
        possible=set()
        for p in range((nlo+pp-1)//pp*pp,nhi+l,pp):
            possible.update(range(max(nlo,p-l+1),min(nhi,p)+1))
        for b in sorted(possible):
            checks[2]+=1
            if A[a]==B[b]:
                wc+=1
                if h2:
                    h.append((a,b,'early-prime' if early else 'early-two-prime-only',True))
    assert d==u[k,l],(k,l,d,u[k,l])
    assert len(e)==v[k,l][0] and wc==v[k,l][1] and h==v[k,l][2],(k,l,e,wc,h,v[k,l])
print("early_start_limit",bound,"largest_tabulated_point",maxpoint,"widths",len(u),"checks",checks)
