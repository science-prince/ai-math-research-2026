#!/usr/bin/env python3
"""Literal old/new inventory and whole modular Walecki replay."""
from collections import Counter, defaultdict
from itertools import pairwise
from random import Random

def E(a,b):
    assert a!=b
    return (min(a,b),max(a,b))

def path_edges(p):
    return [E(a,b) for a,b in pairwise(p)]

def Z(r,n,mod=None):
    p=[r+j//2 if j%2==0 else r-(j+1)//2 for j in range(n)]
    return p if mod is None else [v%mod for v in p]

def slot(r,n):
    return Z(r,1+min(2*r,2*(n-r)-1))

def inventory(n,I):
    old,new=set(),set()
    for r,(p,q) in I.items():
        assert p==slot(r,n) and p[0]==r and len(p)==len(set(p))
        assert len(q)==len(set(q)) and set(q)<=set(p) and q[-1]==p[-1]
        op,np=path_edges(p),path_edges(q)
        assert len(set(op))==len(op) and len(set(np))==len(np)
        assert not old.intersection(op) and not new.intersection(np)
        old.update(op); new.update(np)
    assert len(old)==n*(n-1)//2 and new<=old
    return old-new

def bouquet(odds=(),evens=(),arms=(),pairs=0):
    assert all(x>=3 and x%2==1 for x in odds)
    assert all(x>=4 and x%2==0 for x in evens)
    assert all(x>=2 for x in arms) and pairs>=0
    a=0               # new tile has usable leaf labels [a+1..]
    r_active=set()    # even right label of each pair of deleted hub spokes
    trim={}
    planned=set()
    pads=set()
    stubs=[]
    def Fpath(p):
        s=path_edges(p)
        assert not planned.intersection(s)
        planned.update(s)
    def singles(*vertices):
        stubs.extend(vertices)
        for v in vertices: Fpath([0,v])
    def pair_edges(lo,hi):
        # Trim the consecutive interval path lo,lo+1,...,hi, inclusive.
        for r in range(lo+1,hi+1):
            assert r not in trim
            trim[r]=1

    if odds:
        r=a+2
        singles(a+1)
        r_active.add(r)
        for ell in odds:
            end=r+ell-2
            pair_edges(r,end)
            Fpath([0]+list(range(r,end+1))+[0])
            r=end+1
            r_active.add(r)
        singles(r)
        a=r

    for ell in evens:
        if ell==4:
            r_active.add(a+4)
            trim[a+3]=2
            Fpath([0,a+3,a+2,a+4,0])
            pads.add(a+1)
            a+=4
        else:
            r=a+ell
            r_active.update([a+2,r])
            pair_edges(a+2,r-2)
            trim[r]=3  # drop donor's first edge separately; trim indices 1..3
            Fpath([0,r-1,r+1]+list(range(r-2,a+1,-1))+[0])
            singles(a+1,r)
            pads.add(r+2)
            a=r+2

    for ell in arms:
        r_active.add(a+2)
        end=a+ell+1
        pair_edges(a+2,end)
        Fpath([0]+list(range(a+2,end+1)))
        singles(a+1)
        if ell%2==0: pads.add(end+1)
        a=end+(ell%2==0)

    for _ in range(pairs):
        r_active.add(a+2)
        singles(a+1,a+2)
        a+=2

    # Build replacement independently from the desired graph.
    n=a+1
    I={}
    for r in range(n):
        p=slot(r,n)
        cut=int(r in r_active)
        # Every donor is an even root, and every donated first edge stays
        # active (it is restored as a different row's shortcut).
        if cut:
            assert p[:2]==[r,r-1]
        q=p[cut:]
        if 2*r in r_active:
            assert q[-3:]==[2*r-1,0,2*r]
            q=q[:-2]+q[-1:]                  # select this spoke-pair shortcut
        if r in trim:
            end=trim[r]
            assert end>cut and len(p)>end
            assert q[:end-cut+1]==p[cut:end+1] and min(p[cut:end+1])>0
            q=q[end-cut:]
        I[r]=(p,q)
    F=inventory(n,I)
    assert F==planned
    deg=Counter(v for e in F for v in e)
    assert set(range(1,n))-set(deg)==pads
    b=2*bool(odds)+2*sum(x>4 for x in evens)+len(arms)+2*pairs
    assert len(stubs)==b
    assert len(pads)==len(evens)+sum(x%2==0 for x in arms)
    assert deg[0]==2*(len(odds)+len(evens))+len(arms)+b
    assert deg[0]%2==0
    assert sum(deg[v]%2==1 for v in range(n))==b+len(arms)
    # Check shapes without relying on the window labels or construction.
    N=defaultdict(set)
    for x,y in F:
        N[x].add(y); N[y].add(x)
    live=set(range(1,n))-pads
    leaves,cycles,pendants=0,[],[]
    while live:
        u=next(iter(live));todo={u};C=set()
        while todo:
            w=todo.pop()
            if w in C: continue
            C.add(w); todo.update((N[w]-{0})-C)
        live-=C
        di=sorted(len(N[w]-{0}) for w in C)
        adj=sum(0 in N[w] for w in C)
        if len(C)==1: assert di==[0] and adj==1; leaves+=1
        else:
            assert di==[1,1]+[2]*(len(C)-2)
            assert all((0 not in N[w]) or len(N[w]-{0})==1 for w in C)
            if adj==2: cycles.append(len(C)+1)
            else: assert adj==1; pendants.append(len(C))
    assert (leaves,sorted(cycles),sorted(pendants))==(b,sorted(odds+evens),sorted(arms))
    return n,I,F

def global_check(blocks,joins=frozenset()):
    A={};F=set();old=set();a=0
    for k,(n,I,F0) in enumerate(blocks):
        assert n%2==1
        for r,(p,q) in I.items():
            if len(p)<=1: continue
            rr=a+r
            assert rr not in A
            P,Q=[v+a for v in p],[v+a for v in q]
            op=path_edges(P)
            assert not old.intersection(op)
            old.update(op); A[rr]=(P,Q)
        FF={(x+a,y+a) for x,y in F0}
        assert F.isdisjoint(FF);F.update(FF)
        a+=n-(k in joins)
    N=a
    # Isolated missing vertices can make the ambient order even; they create
    # no consumed edges. No dummy label is needed in the two-identical witness.
    if N%2==1:N+=1
    G=set();both=pin=0
    for r in range(N//2):
        p=Z(r,N,N)
        assert p[::-1]==Z(r+N//2,N,N)
        P,X=A.get(r,([p[0]],[p[0]]))
        Q,Y=A.get(r+N//2,([p[-1]],[p[-1]]))
        l,u=len(P),len(Q)
        assert P==p[:l] and Q==p[::-1][:u] and l+u<=N+1
        middle=p[l-1:N-u+1]
        both+=l>1 and u>1;pin+=len(middle)==1
        K=X[:-1]+middle+Y[:-1][::-1]
        assert len(K)==len(set(K))
        pp=path_edges(K)
        assert not G.intersection(pp)
        G.update(pp)
    assert len(G)+len(F)==N*(N-1)//2 and G.isdisjoint(F)
    return N,F,len(G),both,pin

def main():
    tested=Counter()
    def local(odd=(),even=(),arms=(),q=0):
        b=bouquet(tuple(odd),tuple(even),tuple(arms),q)
        tested['local']+=1
        return b
    def whole(bs,join=frozenset()):
        n,F,g,dual,pin=global_check(bs,join)
        tested.update({'whole':1,'edges':g,'dual':dual,'shared_pins':pin})
        return n,F
    for ell in range(3,180):
        b=local(odd=(ell,)) if ell%2 else local(even=(ell,))
        assert (b[0]%2)==1
    for ell in range(2,140):
        local(arms=(ell,))
    for s in (0,1,2,5,21,48):
        local(odd=tuple(3+2*(j%5) for j in range(s)),q=3)
    rng=Random(583132)
    for i in range(240):
        count=rng.randrange(1,6)
        bs=[]
        for j in range(count):
            o=[2*rng.randrange(1,8)+1 for k in range(rng.randrange(4))]
            e=[2*rng.randrange(2,8) for k in range(rng.randrange(4))]
            l=[rng.randrange(2,14) for k in range(rng.randrange(4))]
            bs.append(local(o,e,l,rng.randrange(3)))
        jn={j for j in range(count-1) if rng.randrange(2)}
        whole(bs,jn)
    for L in (181,302,455,588):
        b=local(odd=(3,L if L%2 else L+1),even=(4,L if L%2==0 else L+1),arms=(3,4,9),q=4)
        whole([b])
    for q in (0,1,4,9,16):
        # Equal blocks, no padding of global N: connected via complete
        # cross-block graph, actual even-degree core exactly a clique.
        b=local(odd=(3,7),even=(4,8),arms=(2,5,7),q=q)
        n,F=whole([b,b])
        k=b[0]; assert n==2*k and max(Counter(v for e in F for v in e).values())>=3
        d=Counter(v for e in F for v in e)
        J={v for v in range(n) if d[v]%2}
        assert len(J)==2*(2+2+3+2*q+3)
        assert all(x not in J or y not in J for x,y in F)
        assert min((n-1-d[v] for v in range(n)))>=k
        tested['literal_H3_clique_core']+=1
    print(dict(sorted(tested.items())))

if __name__=='__main__':
    main()
