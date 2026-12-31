#!/usr/bin/env python3
"""Simple exact checks for root recovery and anchored metric reconstruction."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from importlib.util import spec_from_file_location, module_from_spec

sp=spec_from_file_location('wedge_audit',Path(__file__).with_name('audit-marked-wedges.py'))
P=module_from_spec(sp);sp.loader.exec_module(P)
comps=P.comps; mon=P.mon; edge=P.edge; adj=P.adj; canonical=P.canonical

def forests(W,E):
    S=sorted(E)
    for z in range(1<<len(S)):
        yield comps(len(W),[e for i,e in enumerate(S) if z>>i&1])

def root_audit(W,E,r):
    w=W[r]; F={0}
    for i,u in enumerate(W):
        if i!=r:F|={v+u for v in F}
    B={w+x for x in F}
    assert not F&B
    rooted=Counter(); ordinary=Counter()
    for Q in forests(W,E):
        D=[sum(W[x] for x in c) for c in Q]
        i=next(i for i,c in enumerate(Q) if r in c)
        rooted[D[i],tuple(sorted(D[:i]+D[i+1:]))]+=1
        ordinary[tuple(sorted(D))]+=1
    marks=Counter()
    for Q,c in ordinary.items():
        assert sum(h in B for h in Q)==1
        x=next(i for i,h in enumerate(Q) if h in B)
        marks[Q[x],Q[:x]+Q[x+1:]]+=c
    assert rooted==marks
    G=adj(len(W),E)
    def multiply(A,B):
        C=Counter()
        for (a,X),m in A.items():
            for (b,Y),n in B.items():C[a+b,tuple(sorted(X+Y))]+=m*n
        return C
    def recurse(u,p):
        R=Counter({(W[u],()):1})
        for v in G[u]-{p}:
            Q=recurse(v,u)
            # Evaluate the rooted piece at x_h for z^h, adding the deleted edge case.
            L=Counter(Q)
            for (h,X),m in Q.items():L[0,tuple(sorted((h,)+X))]+=m
            R=multiply(R,L)
        return R
    assert recurse(r,-1)==rooted
    return len(F),len(ordinary),len(rooted)

def catalogue(W,E):
    C=Counter({(w,):k for w,k in Counter(W).items()})
    # Monomials for all forest sizes, taken independently of the proof's
    # assumption that no cancellation is possible.
    for Q in forests(W,E):
        Q=[c for c in Q if len(c)>1]
        if not Q:continue
        h=[sum(W[x] for x in c) for c in Q]
        w=[W[x] for c in Q for x in c]
        assert not set(h)&set(w), (h,w)
        R=mon(h,w)
        if sum(max(0,a) for i,a in R)==1:
            U=tuple(i for i,a in R for j in range(-a) if a<0)
            C[U]+=1
    return C

def truth_catalogue(W,E):
    A=adj(len(W),E)
    C=Counter()
    for z in range(1,1<<len(W)):
        X={u for u in range(len(W)) if z>>u&1}
        p=[min(X)];seen=set(p)
        for v in p:
            for u in (A[v]&X)-seen:seen.add(u);p.append(u)
        if seen==X:C[tuple(sorted(W[v] for v in X))]+=1
    return C

def degree_counts(W,E):
    k=len(W); ctr=Counter(W); stats=[Counter() for _ in W]
    for Q in forests(W,E):
        j=k-len(Q)
        Q=[c for c in Q if len(c)>1]
        h=[sum(W[x] for x in c) for c in Q]
        u=[W[x] for c in Q for x in c]
        R=dict(mon(h,u))
        for w,t in ctr.items():stats[j][w]+=t+min(0,R.get(w,0))
    Out=Counter()
    from math import comb
    for w in ctr:
        A=[0]*k
        for j in range(k-1,-1,-1):
            A[j]=stats[j][w]-sum(comb(i,j)*A[i] for i in range(j+1,k))
            if A[j]:Out[w,k-1-j]=A[j]
    G=adj(k,E)
    assert Out==Counter((w,len(G[i])) for i,w in enumerate(W))
    return Out

def recover_metric(W,E):
    C=catalogue(W,E)
    assert C==truth_catalogue(W,E)
    ctr=Counter(W)
    L=sorted(w for w in ctr if ctr[w]==1)
    def minima(b,c):
        d=min(len(U) for U in C if b in U and c in U)
        opts=[U for U in C if len(U)==d and b in U and c in U]
        assert len(opts)==1
        return d-1,sum(opts[0])
    met={}; weights={}
    for b in L:
        for c in L:
            if b==c:met[b,c]=0;weights[b,c]=Fraction(0)
            else:
                t,x=minima(b,c)
                met[b,c]=t
                weights[b,c]=Fraction(x)-Fraction(b+c,2)
    X=set()
    for b,c in combinations(L,2):
        D=met[b,c]
        for t in range(D+1):
            V=[]
            for w in L:
                r=met[b,w]+D-met[c,w];s=met[b,w]+met[c,w]-D
                assert r%2==s%2==0
                V.append(s//2+abs(t-r//2))
            X.add(tuple(V))
    X=sorted(X); n=len(X)
    assert n==len(W)
    links={edge(i,j) for i,j in combinations(range(n),2)
                                    if max(abs(a-b) for a,b in zip(X[i],X[j]))==1}
    label={i:L[V.index(0)] for i,V in enumerate(X) if 0 in V}
    if len(ctr)-len(L)==1:
        a=next(k for k in ctr if ctr[k]>1)
        R=[label.get(i,a) for i in range(n)]
    else:
        G0=adj(n,links);R=[None]*n
        D=degree_counts(W,E)
        suppress={u for u in range(n) if len(G0[u])==2 and u not in label}
        tags=[w for w in ctr if ctr[w]>1 and D[w,2]>0]
        assert len(tags)<=1 and (len(tags)==1)==bool(suppress)
        a0=tags[0] if tags else 0
        spans={}
        V=set(range(n))-suppress
        G=[set() for _ in range(n)]
        for u in V:
            for q in G0[u]:
                store=[]; prev=u
                while q in suppress:
                    store.append(q);v=next(iter(G0[q]-{prev}));prev,q=q,v
                spans[u,q]=len(store)
                G[u].add(q)
        for u in suppress:R[u]=a0
        def from_side(u,v):
            if u in label:return (label[u],label[u])
            A=[]
            for z in G[u]-{v}:
                U=[(u,z)]
                root=None
                for p,x in U:
                    if x in label:root=label[x];break
                    U.extend((x,y) for y in G[x]-{p})
                assert root is not None
                A.append(root)
            assert len(A)>=2
            return A[:2]
        K={}
        for (u,v),m in spans.items():
            a,b=from_side(u,v);c,d=from_side(v,u)
            t=weights[a,c]+weights[b,d]-weights[a,b]-weights[c,d]
            assert t.denominator==1
            K[u,v]=int(t)-2*m*a0
        p=min(label);R[p]=label[p];Q=[p]
        for v in Q:
            for u in G[v]:
                if R[u] is None:
                    R[u]=K[v,u]-R[v];Q.append(u)
        assert all(R[i]==w for i,w in label.items())
    assert Counter(R)==ctr
    assert canonical(R,links)==canonical(W,E)
    return len(C),len(L),len(links),P.distances(*P.expand_tree(W,E))

def main():
    E={(i,i+1) for i in range(7)}|{(2,8)}
    for W,r in [([2,2,2,4,4,4,6,6,7],8),([3,3,3,4,4,4,5,5,40],8)]:
        vals=root_audit(W,E,r)
        print('visible anchor n=',sum(W),'core',W,sorted(E),'root',r,
              'subset and forest counts',vals)
    W=[2]*7+[9,18,27]
    E={(0,1),(1,2),(0,3),(3,4),(0,5),(5,6),(2,7),(4,8),(6,9)}
    print('metric modular with only three labels and seven repeated internal sites',
          'n=',sum(W),'weights',W,'core edges',sorted(E),recover_metric(W,E))
    W=[10,11,10,11,12,13,14,15,16,17]
    E={(0,1),(1,2),(2,3),(0,4),(0,5),(1,6),(2,7),(3,8),(3,9)}
    print('metric full weighted one-two propagation with two repeated classes',
          'n=',sum(W),'weights',W,'core edges',sorted(E),recover_metric(W,E))
    EE=E-{(1,2)}|{(1,10),(10,11),(2,11)}
    WW=W+[10,10]
    print('metric with two suppressed unlabeled degree-two sites of known common weight',
          'n=',sum(WW),'weights',WW,'core edges',sorted(EE),recover_metric(WW,EE))
    print('PASS')

if __name__=='__main__': main()
