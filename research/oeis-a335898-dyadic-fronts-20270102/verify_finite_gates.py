#!/usr/bin/env python3
"""Independently check the finite overlap rows using exact compressed ranks."""
from functools import lru_cache
from pathlib import Path
import json

V=lambda k:2**k
R={1:6,2:28}
D={2:13,3:111}
for k in range(3,10):
    R[k]=V(k)*(R[k-1]+1)
    if k>=4:D[k]=V(k)*(D[k-1]+1)+(k%2)
R0=[0,1,1,0,1,1,0,1]
L0=[0,1,1,0,1,1,0,1,1,0,1]

def bit(k,s,left):
    return count(k,s,left)-count(k,s-1,left)==1

@lru_cache(None)
def count(k,s,left):
    if not s:return 0
    if not left and k==2:return sum(R0[:s+1])
    if left and k==3:return sum(L0[:s+1])
    v=V(k);q,r=divmod(s,v)
    c=count(k-1,q,left)
    full=(2*v+2)//3
    partial=v*(c%2)+(r if r and bit(k-1,q+1,left) else 0)
    if left:
        h=(c//2)*full+full-(2*v-partial+2)//3
        p=s-1 if k%2 else s
        u,f=divmod(p,v)
        if bit(k-1,u+1,left):
            j=count(k-1,u,left)
            last=((v if j%2 else 2*v)-1-f)%3==0
        else:last=False
        return 2*h+(-last if k%2 else last)
    h=(c//2)*full+(partial+2)//3
    if r:
        last=bit(k-1,q+1,left) and partial%3==1
    else:
        last=bit(k-1,q,left) and (v if c%2 else 2*v)%3==1
    return 2*h-last

rows=json.loads(Path('finite_gates.json').read_text())
for row in rows:
    k=row['k'];left=row['left'];t=int(row['offset']);v=V(k)
    W=(D if left else R)[k-1]+1
    if left:
        limit= v*(D[k-2]+1-2*V(k-1)-4)-W-3
        second=v-1
    else:
        limit=W-2
        second=v+1
    assert 0<=t and t+1<limit
    for d,(a,b) in enumerate(row['two']):
        a,b=int(a),int(b)
        assert (a,b)==(1+(W+t+d)//v,1+(t+d)//second)
        assert bit(k-1,a,left) and bit(k-1,b,left)
print(f'finite_gate_rows={len(rows)}')
N=8_000_000
a=bytearray(N+1);a[1]=a[2]=1
first={1:1}; last={}
for i in range(3,N+1):
    z=a[(i-1)//a[i-1]]+a[(i-2)//a[i-2]]
    a[i]=z;first.setdefault(z,i);last[z]=i
for k in range(2,7):
    v=V(k)
    assert v-2 in first and v+2 in first
    if k>=3:
        Q=R[k-1]+1
        assert (v+1)*Q<first[v+2]<=(v+2)*Q-2
        W=D[k-1]+1
        assert (v-2)*W<=last[v-2]<=(v-1)*W
    print(f'actual k={k} first_minus2={first[v-2]} first_plus2={first[v+2]}')
print('INDEPENDENT_NEAR_POWER_FINITE_EXIT0')
