#!/usr/bin/env python3
"""Exact finite diagnostic for strand annihilation in a one-short-edge tail."""
from math import lcm,isqrt
from hashlib import sha256
import json, sys

def swap(i):
    return 2 if i == 0 else 0 if i == 2 else i

def direct_anchor(k,J):
    d=8*k-1
    r=d+8
    used=[1<<swap(i) for i in range(r)]
    absolute=[{swap(i)} for i in range(min(r,31))]
    refl=[1<<swap(i) if swap(i)>0 else 0 for i in range(r)]
    for x in range(1,J):
        base=max(0,x-r)
        usedtop=1<<(swap(x)-base)
        refblock=1<<(swap(x)-x) if swap(x)>=x else 0
        aBlock={swap(x)}
        for i in range(1,r):
            blocked=used[i]|usedtop
            lo=(blocked+1)&~blocked
            a=base+lo.bit_length()-1
            used[i]|=lo
            usedtop|=lo
            w=refl[i]>>1
            assert bool(w&1)==(a<x)
            if not (w&1):
                v=w|refblock
                b=(v+1)&~v
                assert a>=x and (b.bit_length()-1)==a-x
                refblock|=b
                if b>1:
                    w|=b
            refl[i]=w
            if i<len(absolute) and x<=170:
                y=0
                while y in absolute[i] or y in aBlock: y+=1
                assert a==y
                absolute[i].add(y); aBlock.add(y)
        if x>=r: used=[u>>1 for u in used]
    floor=max(0,J-r)
    seed=tuple(u>>(J-floor) for u in used[d:d+8])
    assert seed==tuple(u>>1 for u in refl[d:d+8])
    return seed

def step(q,b):
    if q&1: return q>>1,0
    v=q|b
    c=(v+1)&~v
    return (q|c)>>1,c

def advance(states,m):
    b=(1<<m)-1
    out=[]
    for q in states:
        v,c=step(q,b)
        out.append(v)
        b|=c
    return tuple(out),b

def least(word):
    n=len(word)
    ds=sorted({d for p in range(1,1+isqrt(n)) if n%p==0 for d in [p,n//p]})
    for d in ds:
        if all(word[i]==word[i%d] for i in range(d,n)):
            return d
    raise AssertionError

def forcing(states,m,limit):
    states=states[:7]
    seen={}
    caps=[]
    while states not in seen:
        if len(caps)>=limit: return None
        seen[states]=len(caps)
        states,b=advance(states,m)
        caps.append(b)
    period=caps[seen[states]:]
    return caps,seen[states],len(period),least(period)



def last_turn(w,b):
    if w&1: return w//2,b
    g=next(d for d in range(30) if not ((w|b)>>d)&1)
    return (w+(1<<g))//2,b+(1<<g)

def verify_alt():
    from math import gcd
    from collections import Counter
    k,J,m,S=2,243,8,12
    orig=direct_anchor(k,J)
    assert orig==(69,186,234,279,1016,37,1754,261)
    six=orig[:6]
    st=six
    old=[]
    for _ in range(3600):
        st,b=advance(st,m)
        assert b<1<<S
        old.append(b)
    assert st==six
    old_primitive=least(old)
    P=len(old)
    w=138
    trace=[]
    for b in old:
        w,out=last_turn(w,b)
        assert out<1<<S
        trace.append(out)
    assert w==138
    dlist=[]
    for x in range(P):
        disps=[d for d in range(m,S) if not (trace[x]>>d)&1]+[-d for d in range(m,S) if not (trace[(x-d)%P]>>d)&1]
        assert len(disps)==1
        dlist.append(disps[0])
    def F(x): return x+dlist[x%P]
    for x in range(P): assert F(F(x))==x
    # Here x is an offset from genuine absolute anchor J=243.
    reps=[x for x in range(-2*S+1,0) if F(x+S)>=0]
    assert len(reps)==S
    labs={x:j for j,x in enumerate(reps)}
    def lab(x):
        road=[]
        while x not in labs:
            road.append(x)
            x=F(x)-S if x>=0 else F(x+S)
        i=labs[x]
        for t in road: labs[t]=i
        return i
    pi=[lab(x+P) for x in reps]
    assert sorted(pi)==list(range(S))
    contacts=set()
    for x in range(P):
        if not x<F(x): continue
        u,v=lab(x),lab(F(x))
        new=tuple(sorted((u,v)))
        while new not in contacts:
            contacts.add(new)
            new=tuple(sorted(pi[j] for j in new))
    missing=[(a,b) for a in range(S) for b in range(a+1,S) if (a,b) not in contacts]
    assert len(missing)==1
    live=set(missing[0])
    assert {pi[j] for j in live}==live
    def G(x):
        assert not (lab(x) in live and lab(x-S) in live)
        return x+S if lab(x) in live else x-S if lab(x-S) in live else F(x)
    for x in range(P): assert G(G(x))==x and x!=G(x)
    def pending(g,X):
        return sum(1<<(x-X) for x in range(X,X+S) if g(x)<X)
    mask=pending(G,0)
    assert mask.bit_count()%2==J%2
    assert (mask^pending(F,0)).bit_count()==2
    q=orig[:6]+(138,mask)
    st=q
    ups=[]
    for x in range(P):
        st,b=advance(st,m)
        assert st[-1]==pending(G,x+1)
        if G(x)-x==S: ups.append(x)
    assert st==q and ups
    # The same two-lane construction in an independent one-column rule
    # throughout one full state return compares signed G(x) as well.
    last=q[-1]
    trace2=[]
    for x in range(P):
        if last&1:
            assert G(x)<x
        else:
            v=last|trace[x]
            g=next(d for d in range(S+1) if not (v>>d)&1)
            assert G(x)==x+g
        last,_=last_turn(last,trace[x])
        trace2.append(G(x)-x+S)
    assert last==q[-1]
    print(json.dumps(dict(actual=orig,alternative=q,earlier6Period=3600,
        overlap=6,earlier6BlockPeriod=old_primitive,overflowCount=len(ups),firstAbsolute=J+ups[0],missing=missing,
        seedHamming=(q[-1]^orig[-1]).bit_count(),birthDigest=sha256(bytes(trace2)).hexdigest()),separators=(',',':')))
    # Keep the genuine eighth seed and only perturb seventh; neither result
    # can be mistaken for an alteration of the actual original boundary.
    extra={}
    for seventh in [138,648,1367,1877]:
        w=seventh; forcing=[]
        for b in old:
            w,out=last_turn(w,b);forcing.append(out)
        assert w==seventh
        q=orig[-1];seen={}
        while q not in seen:
            before=q
            births=0
            for b in forcing:
                q,bb=last_turn(q,b)
                births+=bool(bb&(1<<S))
            seen[before]=[q,births]
        extra[seventh]=[q,seen[q][1],len(seen)]
    assert extra[1367]==[137,590,2]
    seven=orig[:6]+(1367,)
    eight=seven+(orig[-1],)
    state=eight
    over=[]
    stream=[]
    for t in range(7200):
        # Compare autonomous six streams against actual earlier-plane forcing.
        assert advance(state[:6],m)[1]==old[t%P]
        wit,block7=advance(state[:7],m)
        nxt,block8=advance(state,m)
        assert nxt[:7]==wit and block7<1<<S
        col=(block8^block7).bit_length()-1 if block8!=block7 else 0
        if col==S: over.append(J+t)
        stream.append(col)
        state=nxt
        if t+1==P: assert state==seven+(137,)
    assert state==seven+(137,)
    assert sum(int(x==S) for x in stream[P:])==590
    assert (1367^1754).bit_count()==6 and (1367).bit_count()==(1754).bit_count()==7
    print(json.dumps(dict(lastFixed=orig[-1],altSeventh=extra,
        onlySeventhSeedChanged=eight,steady=state,first=over[0],
        firstSteady=next(t for t in over if t>=J+P),
        leastSteadyLastBirthPeriod=least(stream[P:]),
        steadyDigest=sha256(bytes(stream[P:])).hexdigest()),separators=(',',':')))

if __name__=="__main__": verify_alt()
