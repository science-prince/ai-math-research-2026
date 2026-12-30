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

def analyze(k,J,q0,cap=750000):
    m,S=4*k,4*k+4
    seed=direct_anchor(k,J)
    cache=forcing(seed,m,cap)
    if cache is None:
        print(json.dumps(dict(k=k,J=J,seven_no_cycle_through=cap)),flush=True)
        return
    caps,transient,P7,P=cache
    if max(caps[transient:]) >= 1<<S:
        print(json.dumps(dict(k=k,J=J,prefix=transient,P7=P7,P=P,seven_bad_cycle=True)),flush=True)
        return
    def block(x):
        t=x-J
        return caps[t if t<len(caps) else transient+(t-transient)%P]
    # After the transient reconstruct the unique residual F edge. A negative
    # direction can be tested on its own preceding origin, so extend forcing
    # periodically backward when reconstructing the ideal two-sided reference.
    def cycblock(x):
        return caps[transient+(x-J-transient)%P]
    fd=[]
    for x in range(J,J+P):
        d1=[d for d in range(m,S) if not cycblock(x)&(1<<d)]
        d2=[-d for d in range(m,S) if not cycblock(x-d)&(1<<d)]
        assert len(d1)+len(d2)==1,(x,d1,d2)
        fd.append((d1+d2)[0])
    def F(x): return x+fd[(x-J)%P]
    for x in range(J,J+P):
        assert F(F(x))==x and x!=F(x)
    def U(x): return F(x)-S
    def T(x): return F(x+S)
    def E(x): return min(x,F(x))

    # Concrete recurrence is needed at both endpoints of every F pair used
    # by the event model. Wait for old pending edges and enough steady past.
    cut=J+transient+5*S
    reps=[u for u in range(cut-2*S+1,cut) if T(u)>=cut]
    assert len(reps)==S
    ids={u:i for i,u in enumerate(reps)}
    labels=ids.copy()
    def lab(x):
        changed=[]
        while x not in labels:
            changed.append(x)
            x=U(x) if x>=cut else T(x)
        answer=labels[x]
        for y in changed: labels[y]=answer
        return answer
    pi=[lab(u+P) for u in reps]
    assert sorted(pi)==list(range(S))
    cycles=[]
    done=set()
    for i in range(S):
        if i in done: continue
        nest=[]
        while i not in done:
            done.add(i); nest.append(i); i=pi[i]
        cycles.append(nest)
    least_lane_repeat=lcm(*(len(c) for c in cycles))
    first={}
    for x in range(cut,cut+P):
        y=F(x)
        if y<x: continue
        a,b=lab(x),lab(y)
        assert a!=b
        start=tuple(sorted((a,b)))
        j=0
        while True:
            pair=tuple(sorted((a,b)))
            first[pair]=min(first.get(pair,x+j*P),x+j*P)
            a,b=pi[a],pi[b]; j+=1
            if tuple(sorted((a,b)))==start: break
        assert j<=max(S,S*S//4) and least_lane_repeat%j==0
    events=sorted((t,a,b) for (a,b),t in first.items())
    init_reps=[]
    for u in reps:
        while E(u)>=cut: u=U(u)
        while E(T(u))<cut: u=T(u)
        assert cut-S<=u<cut+S
        init_reps.append(u)
    missing=[[i,j] for i in range(S) for j in range(i+1,S) if (i,j) not in first]
    reference_pop=sum(F(y)<cut for y in range(cut,cut+S))
    assert reference_pop%2==cut%2
    print(json.dumps(dict(k=k,J=J,P7=P7,P=P,burn=transient,S=S,cut=cut,edges=len(events),missing_degree_hist=sorted({i:sum(1 for j in range(S) if sum(j in e for e in missing)==i) for i in sorted({sum(j in e for e in missing) for j in range(S)})}.items()),cycle_lengths=sorted(map(len,cycles)),
        pair_delay=max(t for t,_,_ in events)-cut,phase_digest=sha256(json.dumps([fd,pi,events],separators=(',',':')).encode()).hexdigest())),flush=True)
    if not q0 or q0=='actual': seeds=[seed[-1]]
    elif q0=='census':
        assert k==1 and J==127 and seed[-1]==118
        seeds=[118,22,70,98,112,124,1]
    else: seeds=[seed[-1],int(q0)]
    answers=[]
    for initial in seeds:
        q=initial
        upper=max(cut+3*S,max(t for t,_,_ in events)+3*S,P*least_lane_repeat+cut+2*S)
        # No need to replay a potentially huge full state-order multiple.
        # Enough to cover all first-pair events plus a fresh forcing period.
        upper=min(upper,max(t for t,_,_ in events)+max(P,4*S)+5*S)
        trace=[]
        for x in range(J,upper):
            q,c=step(q,block(x))
            assert c<=1<<(2*m+6)
            trace.append(c.bit_length()-1 if c else 0)
        def long(x):
            assert x>=J
            return trace[x-J]==S
        for x in range(cut-S+(2*S),upper):
            assert long(x)==(long(U(x)) and not long(x-S)),(k,x,U(x),F(x))
        A={i for i,u in enumerate(init_reps) if long(u)}
        alive=set(A)
        deaths=[]
        for t,a,b in events:
            if {a,b}<=alive:
                alive-={a,b};deaths.append((t,a,b))
        # Independent check of the complete (not pair-compressed) time stream.
        alive2=set(A)
        for x in range(cut,upper-S):
            y=F(x)
            if x<y:
                a,b=lab(x),lab(y);both=a in alive2 and b in alive2
                if both: alive2-={a,b}
                assert long(x)==(a in alive2) and long(y)==(b in alive2),(k,x,y,sorted(alive2),a,b)
        assert alive==alive2
        assert len(A)%2==len(alive)%2
        assert all(not {a,b}<=alive for _,a,b in events)
        # At a far physical cut, match endpoint-mask Hamming distance to
        # active strands. Recompute the actual mask from its initial condition.
        final_cut=upper-S
        final=initial
        for x in range(J,final_cut): final,_=step(final,block(x))
        ref=sum(1<<d for d in range(S) if F(final_cut+d)<final_cut)
        assert (final^ref).bit_count()==len(alive)
        answers.append(dict(seed=initial,initial=sorted(A),remaining=sorted(alive),hamming=(final^ref).bit_count(),deaths=deaths))
    print(json.dumps(dict(k=k,signatures=answers)),flush=True)

if __name__=='__main__':
    args=sys.argv[1:]
    cases={1:127,2:147,3:243,4:6297,5:9655,6:7077,7:8691,8:34888,9:580200,10:76363,11:44029,12:196728,13:104853,14:385201,15:868704,18:353912,20:464861,23:892502}
    choose=[int(a) for a in args] or [1,2,3,4,5,6,7,8]
    for k in choose:
        analyze(k,cases[k],'census' if k==1 else 'actual')
