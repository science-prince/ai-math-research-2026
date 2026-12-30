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

def only_step(w,b):
    if w&1:
        return w>>1
    u=w|b
    return (w|((u+1)&~u))>>1

def val(s):
    return tuple(sum(1<<d for d in w) for w in s)

def reach_obstruction():
    from itertools import islice
    K,J,P=20,127,5880
    raw=list(islice(bitcolumns(15),J+P-1))
    col={j:c for j,c,_ in raw}
    col[0]=[boundary(i) for i in range(15)]
    pending={j+1:p for j,_,p in raw}
    # Full absolute mex, not shifted masks, independently reproduces first 160 columns.
    for j,c in enumerate(plain(15,160),1):
        assert c==col[j]
    block={j:sum(1<<(v-j) for v in col[j][:14] if v>=j) for j in range(K,J+P)}
    images={}
    for w in range(1<<14):
        if w.bit_count() & 1: continue
        z=w
        for j in range(K,J):
            z=only_step(z,block[j])
        images[z]=images.get(z,0)+1
    assert images=={22:2189,70:807,98:113,112:2,118:5080,124:1}
    print("image histogram",sorted(images.items()))
    corpus=[]
    for w in sorted(images):
        base=val(mask_state(pending[J][7:14]+(w,)))
        st=mask_state(base)
        seen={}
        trace=[]
        while st not in seen:
            seen[st]=len(trace)
            st,bo=set_step(st,4)
            trace.append(bo)
            assert len(trace)<=P
        assert seen[st]==0 and val(st)==base
        last=list(zip(*trace))[-1]
        cen=tuple((d,last.count(d)) for d in sorted(set(last)))
        assert all(max(bo[:-1])<=7 for bo in trace)
        assert (len(trace),least(last),cen)==((840,84,((0,420),(6,20),(7,400))) if w==118 else (5880,588,((0,2940),(6,100),(7,1400),(8,1440))))
        corpus.extend(trace)
        print("cycle",w,len(trace),least(last),cen)
    # At x=20, alter two undirected edges; otherwise fix the exact original prehistory.
    past=[col[j][-1] for j in range(K)]
    alt=past.copy()
    for u,v in [(5,18),(10,20)]:
        alt[u]=v
        if v<K:alt[v]=u
    assert [(u,past[u],alt[u]) for u in range(K) if past[u]!=alt[u]]==[(5,10,18),(10,5,20),(18,29,5)]
    assert set(alt)==(set(past)-{10,29})|{18,20}
    assert len(set(alt))==K and alt[0]==14 and alt[14]==0
    # For closing vertices >=20, also check that earlier rows cannot use the same edges.
    assert all(0<abs(v-u)<=14 and v not in col[u][:14] and u not in col[v][:14] and (v>=K or alt[v]==u) for u,v in enumerate(alt))
    used=sum(1<<v for v in alt)
    seed=used>>K
    assert (seed,pending[K][-1])==(257,768)
    assert (seed^pending[K][-1]).bit_count()==2 and seed.bit_count()==pending[K][-1].bit_count()==2
    last_before=seed
    first=None
    abs_trace=[]
    last14=alt.copy()
    for j in range(K,J+P):
        # Next last value is literal mex of exact full earlier column plus entire altered row prefix.
        blocked=sum(1<<v for v in col[j][:14])
        allowed=blocked|used
        b=(allowed+1)&~allowed
        nxt=b.bit_length()-1
        used|=b
        last14.append(nxt)
        assert 0<abs(nxt-j)<=14 and (nxt>j or last14[nxt]==j)
        last_after=only_step(last_before,block[j])
        assert last_after==used>>(j+1),(j,nxt,last_before,last_after)
        assert (last_before^pending[j][-1]).bit_count()==2
        last_before=last_after
        if j==J-1: assert last_before==22
        if j>=J and nxt-j>7 and first is None:
            first=(j,nxt)
        abs_trace.append(nxt-j+14)
    assert last_before==22 and len(abs_trace)==J+P-K and first==(132,140)
    print("two-edge alternative",alt,"seed",seed,"seed at127",22,"Hamming gap",2)
    print("absolute-mex vs scalar endpoint mask",len(abs_trace),"checks; periodic portion first overlong edge",first)
    print("census trace SHA256",sha256(bytes(v for c in corpus for v in c)).hexdigest())
    print("absolute trace SHA256",sha256(bytes(abs_trace)).hexdigest())

if __name__=="__main__":
    reach_obstruction()
