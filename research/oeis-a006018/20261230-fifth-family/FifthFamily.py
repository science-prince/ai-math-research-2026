#!/usr/bin/env python3
"""An explicit synchronized compact-first-four tail with true fifth overflow."""
from hashlib import sha256
from math import lcm
import json,sys

def functions(m):
    S=m+2; L=S+1
    def f1(x): return x+m if x%(2*m)<m else x-m
    def f2(x): return 2*x-f1(x)
    def f3(x): return x+(m+1) if x%2==0 else x-(m+1)
    def residual(x): return 2*x-f3(x)
    def f4(x):
        r=x%(2*S)
        if r in (0,1): return x+S
        if r in (S,S+1): return x-S
        return residual(x)
    def f5(x):
        r=x%(2*S)
        if r==0:return x+L
        if r==L:return x-L
        if r==1:return x+S-1
        if r==S:return x-S+1
        return x+S if r<S else x-S
    return f1,f2,f3,f4,f5

def replay(m):
    assert m>=4 and m%4==0
    S=m+2;L=S+1;P=lcm(2*m,2*S)
    assert P==m*S
    fs=functions(m)
    def mask(f,x):
        return sum(1<<d for d in range(L) if f(x+d)<x)
    initial=tuple(mask(f,0) for f in fs)
    assert all(w.bit_count()%2==0 for w in initial)
    state=initial
    long=[]
    digest=sha256()
    for x in range(P):
        block=set(range(m))
        before=state
        new=[]
        gaps=[]
        for i,f in enumerate(fs):
            y=f(x);d=y-x
            assert f(y)==x and y!=x
            assert m<=abs(d)<=[m,m,m+1,S,L][i]
            assert f(x+P)==y+P
            assert all(fs[j](x)!=y for j in range(i))
            occupied={h for h in range(L) if (before[i]>>h)&1}
            assert (0 in occupied)==(y<x)
            if 0 not in occupied:
                first=next(d for d in range(L+1) if d not in block and d not in occupied)
                assert first==d
                occupied.add(d);block.add(d)
            gaps.append(max(d,0))
            bits=sum(1<<(h-1) for h in occupied if h>0)
            assert bits==mask(f,x+1)
            assert bits.bit_count()%2==(x+1)%2
            new.append(bits)
        state=tuple(new)
        if gaps[-1]==L:long.append(x)
        digest.update(bytes(d%256 for d in gaps))
    assert state==initial
    assert long==list(range(0,P,2*S))
    return dict(m=m,W=P,lastPeriod=2*S,fifthExcess=len(long),initial=initial,digest=digest.hexdigest())

if __name__=="__main__":
    for m in [int(x) for x in sys.argv[1:]] or [4,8,12,16,20,24,28,32,40,60,80,100]:
        print(json.dumps(replay(m),separators=(',',':')),flush=True)
