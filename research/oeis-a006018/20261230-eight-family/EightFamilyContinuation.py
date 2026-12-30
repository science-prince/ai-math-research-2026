#!/usr/bin/env python3
"""Explicit all-eight continuation of the abstract FifthFamily; not a real origin."""
from hashlib import sha256
from math import lcm
import json,struct,sys

def mates(m,x):
    d=m+1;S=m+2;L=m+3;r=x%(2*S)
    a=m if x%(2*m)<m else -m
    b=d if x%2==0 else -d
    fourth=S if r in (0,1) else -S if r in (S,S+1) else -b
    fifth=L if r==0 else -L if r==S+1 else d if r==1 else -d if r==S else S if r<S else -S
    sixth=-S if r<S else S
    seventh=-d if r==0 else d if r==S+1 else L if x%2==0 else -L
    eighth=L if x%2 else -L
    return tuple(x+s for s in (a,-a,b,fourth,fifth,sixth,seventh,eighth))

def replay(m):
    assert m>=4 and m%4==0
    S=m+2;L=m+3;P=lcm(2*m,2*S)
    assert P==m*S
    def pending(i,x):
        return {y for y in range(x,x+L) if mates(m,y)[i]<x}
    initial=[pending(i,0) for i in range(8)]
    assert [len(s) for s in initial]==[0,m,m//2,m//2,0,S,S//2+1,S//2+1]
    # Independent absolute-set projection: pending from lower boundary only.
    state=[s.copy() for s in initial];h=sha256();births=[0]*8;maxgap=[0]*8
    for x in range(P):
        ys=mates(m,x); assert set(y-x for y in ys)==set(range(-L,-m+1))|set(range(m,L+1))
        blocked=set(range(x-m+1,x+m))
        for i,y in enumerate(ys):
            assert mates(m,y)[i]==x and mates(m,x+P)[i]==y+P
            assert m<=abs(y-x)<=[m,m,m+1,S,L,S,L,L][i]
            if x in state[i]:
                assert y<x
                state[i].remove(x)
            else:
                assert y>x
                # Check all candidate slots both below and above x in the
                # exterior range: legal iff not blocked and mate not earlier.
                for z in range(x-L,y):
                    if z not in blocked:
                        assert mates(m,z)[i]<x,(m,x,i,z,y)
                z=x
                while z in blocked or z in state[i]: z+=1
                assert z==y,(m,x,i,z,y)
                state[i].add(y)
                births[i]+=1
                maxgap[i]=max(maxgap[i],y-x)
            blocked.add(y)
            assert state[i]==pending(i,x+1)
            assert len(state[i])%2==(x+1)%2
            h.update(struct.pack('>i',y-x))
    assert [set(y-P for y in q) for q in state]==initial
    assert all(z==P//2 for z in births)
    return dict(m=m,P=P,initial=[str(sum(1<<y for y in s)) for s in initial],cross=[len(s) for s in initial],maxgap=maxgap,births=births,digest=h.hexdigest())
if __name__=="__main__":
    for m in [4,8,12,16,20,24,28,32,40,60,80,100]:
        print(json.dumps(replay(m),separators=(',',':')),flush=True)
