#!/usr/bin/env python3
"""Exact center-two slab replay and post-band renewal. No dependencies."""
import argparse, hashlib, struct, time, json

def boundary(i): return 2 if i==0 else 0 if i==2 else i

def plain(R,N):
    used=[{boundary(i)} for i in range(R)]
    ans=[]
    for j in range(1,N):
        block={boundary(j)}
        col=[boundary(j)]
        for i in range(1,R):
            v=0
            while v in block or v in used[i]:
                v+=1
            used[i].add(v); block.add(v); col.append(v)
        ans.append(col)
    return ans

def bitcolumns(R):
    # Before j, all unused v below max(0,j-R) are excluded by the
    # pigeonhole lemma v+i+1<j for each i<R. Keep exact used bits above.
    used=[1<<boundary(i) for i in range(R)]
    j=1
    while True:
        base=max(0,j-R)
        u=boundary(j)
        col=[u]
        block=1<<(u-base)
        for i in range(1,R):
            u=used[i] | block
            b=(u+1)&~u
            v=base+b.bit_length()-1
            used[i] |= b
            block |= b
            col.append(v)
        width=j-base
        # at j+1, pending endpoints >= j+1 from origins <j+1:
        yield j,col,tuple(u>>(width+1) for u in used)
        j+=1
        if j>R: used=[w>>1 for w in used]

from hashlib import sha256
from struct import pack

def set_step(state,m):
    lower=set()
    result=[]
    born=[]
    for occupied in state:
        remain={d-1 for d in occupied if d>0}
        if 0 in occupied:
            born.append(0)
        else:
            a=m
            while (a-1 in remain) or (a in lower):
                a+=1
            lower.add(a)
            born.append(a)
            remain.add(a-1)
        result.append(frozenset(remain))
    return tuple(result),tuple(born)

def mask_state(masks):
    return tuple(frozenset(d for d in range(w.bit_length()) if (w>>d)&1) for w in masks)

def least(seq):
    p=len(seq)
    return next(d for d in range(1,p+1) if p%d==0 and all(seq[i]==seq[(i+d)%p] for i in range(p)))


def exact_obstruction():
    # 15 true rows are needed for the first 8 post-band colors.
    J=127
    for j,c,p in bitcolumns(15):
        if 20<=j<=28: assert max(c[:7])<=j+3
        if j+1==J:
            actual=tuple(p[7:15])
            break
    lower=(1,14,8,22,49,11,13)
    assert actual[:7]==lower and actual[7]!=1
    fake=mask_state(lower+(1,))
    genuine=mask_state(actual)
    phases=[]
    for t in range(42):
        fake,_=set_step(fake,4)
        genuine,_=set_step(genuine,4)
        assert fake[:7]==genuine[:7]
        if t in (0,6,13,41):
            phases.append([t+1,tuple(sum(1<<v for v in w) for w in fake)])
    state=lambda s: tuple(sum(1<<d for d in w) for w in s)
    assert state(fake)==(8,7,26,7,13,16,37,127)
    start=fake
    trace=[]
    bad=[]
    cap=0
    snap=[]
    for t in range(5880):
        assert fake[:7]==genuine[:7]
        assert all(len(w)%2==(J+42+t)%2 for w in fake)
        cap=max(cap,*(max(w,default=0) for w in fake))
        fake,b=set_step(fake,4)
        genuine,g=set_step(genuine,4)
        if t%840==839:snap.append(state(fake))
        assert all(gv<=7 for gv in g)
        if max(b)>7: bad.append((t,b,g))
        trace.append(b)
    assert fake==start
    periods=[least(list(row)) for row in zip(*trace)]
    assert periods==[8,8,10,60,60,84,84,588]
    assert bad[0][0]==7 and bad[0][1]==(4,0,0,6,5,0,7,8)
    print("actual cut",J,actual,"phase data",phases)
    print("phase anchors every840",snap)
    print("paired-cycle witness",periods,"violations",len(bad),"maxPending",cap,"first",bad[0])
    print("SHA",sha256(bytes(v for x in trace for v in x)).hexdigest())
if __name__=="__main__": exact_obstruction()
