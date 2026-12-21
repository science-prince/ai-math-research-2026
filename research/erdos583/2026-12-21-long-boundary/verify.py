#!/usr/bin/env python3
"""Literal integer replay of the prescribed-cycle and mixed-chain repairs."""
from collections import Counter
from itertools import pairwise
from random import Random
import sys

# Closed cycles on 4..7 labels; rightmost inward edge is on a shortest arc.
BASE = {
    4: ((0,2,3,1,0), {1:(1,2),2:(3,0)}),
    5: ((0,3,4,1,2,0), {2:(1,0,4),3:(4,2,3,1)}),
    6: ((0,4,5,1,2,3,0), {1:(1,0,2),2:(3,1,4),3:(2,5,0),4:(5,3,4,2)}),
    7: ((0,5,6,1,2,3,4,0), {2:(1,3,0,2,4),3:(4,1,0,6),4:(3,6,2,5,1),5:(6,4,5,3)}),
}

# Previously verified boundary-growth atoms; no other old recipe is required.
SMALL = {
    1: ((0,2,3,1), {1:(0,1,2),2:(3,0)}),
    2: ((0,3,4,2,1), {1:(0,2),2:(2,3,1,0,4),3:(4,1)}),
    3: ((0,4,5,2,3,1), {1:(0,2),2:(3,0,1,4),3:(2,1,5,0),4:(5,3,4,2)}),
    4: ((0,5,6,2,3,4,1), {1:(0,2),2:(2,1,3,0,4),3:(4,5,1,0,6),4:(3,5,2,4,6,1),5:(6,3)}),
}

def e(a,b):
    assert a != b
    return (min(a,b),max(a,b))

def E(p):
    return {e(a,b) for a,b in pairwise(p)}

def Z(r,n):
    v=[r]
    for i in range(1,n):
        j=(i+1)//2
        v.append(r-j if i%2 else r+j)
    return tuple(v)

def clipped(n,Q):
    P={}
    for r in range(1,n):
        p=Z(r,1+min(2*r,2*(n-r)-1))
        P[r]=(p,Q.get(r,(p[-1],)))
    return P

def audit(n,I):
    old,new=set(),set()
    for r,(p,q) in I.items():
        assert len(p)>1 and p==Z(r,len(p)) and len(set(p))==len(p)
        assert all(0<=v<n for v in p) and len(q)==len(set(q)) and q[-1]==p[-1] and set(q)<=set(p)
        ep,eq=E(p),E(q)
        assert not old&ep and not new&eq
        old|=ep;new|=eq
    assert new<=old
    return old,new

def long_atom(k):
    s,t,M=2*k,3*k,4*k-1
    central=Z(s,M+1)
    donor=Z(t,2*k)
    assert central[-3:]==(1,M,0) and donor[-2:]==(M,s) and min(donor)==s
    missing=(0,M)+central[:-2]
    I={1:((1,0),(0,)), s:(central,donor[:-1]+(1,0)), t:(donor,(s,))}
    old,new=audit(M+1,I)
    assert len(missing)==M+1 and set(missing)==set(range(M+1)) and missing[-1]==1
    assert old-new==E(missing) and (0,1) in new
    return missing,I

def splice(I,F,b,p,J):
    a=b-1
    assert (a,b) in F and I.pop(b)==((b,a),(a,))
    F.remove((a,b))
    for r,(P,Q) in J.items():
        assert a+r not in I
        I[a+r]=(tuple(a+x for x in P),tuple(a+x for x in Q))
    F.update((a+x,a+y) for x,y in E(p))
    return a+len(p)-1

def arcs(n,F):
    N={i:[] for i in range(n)}
    for a,b in F:
        N[a].append(b);N[b].append(a)
    assert all(len(v)==2 for v in N.values()) and n-2 in N[n-1]
    lengths=[];seen={0,n-1}
    for nbr in (n-2,next(v for v in N[n-1] if v!=n-2)):
        count=1;prev=n-1;v=nbr
        while v!=0:
            assert v not in seen
            seen.add(v)
            prev,v=v,next(w for w in N[v] if w!=prev)
            count+=1
        lengths.append(count)
    assert len(seen)==n
    return tuple(lengths)

def gadget(n,d):
    assert 2<=d<=n//2
    slack=n-2*d
    q=slack if slack<=3 else (slack-2)%4
    h=slack-q
    base=4+q if d==2 else 4
    cycle,Q=BASE[base]
    I=clipped(base,Q)
    F=E(cycle)
    b=base-1
    A,B=2,base-2
    if d>2:
        for i in range(d-2):
            j=q+1 if i==0 else 1
            p,Q=SMALL[j]
            b=splice(I,F,b,p,clipped(len(p),Q))
            A,B=A+1,B+j
    assert (A,B)==(d,d+q) and b+1==2*d+q
    assert arcs(b+1,F)==(A,B)
    if h:
        assert 2<=h and h%4==2
        p,J=long_atom((h+2)//4)
        b=splice(I,F,b,p,J)
        # A long graft moves the inward consecutive edge out of the missing graph
        # in general, so the final distance check uses a separate BFS.
    old,new=audit(n,I)
    assert b+1==n and old-new==F
    N={i:[] for i in range(n)}
    for x,y in F:
        N[x].append(y);N[y].append(x)
    frontier={0};seen={0};depth=0
    while n-1 not in frontier:
        depth+=1
        frontier={y for x in frontier for y in N[x]}-seen
        assert frontier
        seen|=frontier
    assert depth==d and len(F)==n and all(len(v)==2 for v in N.values())
    while frontier:
        frontier={y for x in frontier for y in N[x]}-seen
        seen|=frontier
    assert len(seen)==n
    return I,F

def assemble(N,gs):
    assert N%2==0
    tab={};F=set();old=set();new=set()
    for a,L,(I,H) in gs:
        assert 0<=a<a+L<=N
        X,Y=audit(L,I)
        X={(a+x,a+y) for x,y in X};Y={(a+x,a+y) for x,y in Y}
        assert not (old&X) and not(new&Y)
        old|=X;new|=Y
        H={(a+x,a+y) for x,y in H}
        assert not F&H;F|=H
        for r,(p,q) in I.items():
            assert a+r not in tab
            tab[a+r]=(tuple(a+x for x in p),tuple(a+x for x in q))
    assert old-new==F
    covered=set();pcount=dual=touch=0
    for r in range(N//2):
        z=tuple(x%N for x in Z(r,N))
        p,q=tab.get(r,((z[0],),(z[0],)))
        v,w=tab.get(r+N//2,((z[-1],),(z[-1],)))
        a,b=len(p)-1,N-len(v)
        assert p==z[:a+1] and v==z[b:][::-1] and a<=b
        if len(p)>1 and len(v)>1:
            dual+=1;touch+=a==b
        row=q[:-1]+z[a:b+1]+w[:-1][::-1]
        assert len(set(row))==len(row)
        X=E(row)
        assert not covered&X and not F&X
        covered|=X
        pcount+=bool(X)
    assert len(covered)+len(F)==N*(N-1)//2 and pcount<=N//2
    return covered,F,pcount,dual,touch

def main():
    tiny='--quick' in sys.argv
    stat=Counter()
    bank={}
    for n in range(4,8):
        cycle,Q=BASE[n]; old,new=audit(n,clipped(n,Q))
        assert old-new==E(cycle) and len(old)==n*(n-1)//2
        assert tuple(cycle[:3])==(0,n-2,n-1)
    for j,(p,Q) in SMALL.items():
        old,new=audit(len(p),clipped(len(p),Q))
        assert old-new==E(p) and (0,1) in new and p[:3]==(0,len(p)-2,len(p)-1)
        assert len(old)==len(p)*(len(p)-1)//2
    for k in range(1,46 if tiny else 151):
        long_atom(k);stat['unbounded-atom controls']+=1
    for n in range(4,69 if tiny else 241):
        for d in range(2,n//2+1):
            cert=gadget(n,d)
            if n<=65: bank[n,d]=cert
            stat['all exact marked pairs']+=1
            if n>6*d-2:
                stat['beyond prior 6d-2']+=1
    for n in range(242,805,17):
        for d in (2,3,4,12,n//3,n//2):
            gadget(n,d);stat['large-distance controls']+=1

    bridge=({1:((1,0),(0,))},{(0,1)})
    triangle=(clipped(3,{}),{(0,1),(0,2),(1,2)})
    rng=Random(58320261221)
    lengths=[(n,d) for n,d in bank if n<=28]
    def acc(tag,n,Gs,expected_q=0):
        n+=n%2
        A,F,pc,dual,touch=assemble(n,Gs)
        stat[tag]+=1;stat['surviving edges']+=len(A)
        stat['dual orientations']+=dual;stat['shared pin']+=touch
        if expected_q:
            D=Counter(x for e0 in F for x in e0)
            even={v for v in D if D[v]%2==1}
            assert len(even)==2*expected_q
            B={e0 for e0 in F if set(e0)<=even}
            assert len(B)==expected_q and all(sum(v in e0 for e0 in B)==1 for v in even)
            X={e0 for e0 in A if set(e0)<=even}
            assert len(X)==len(even)*(len(even)-1)//2-expected_q
            stat['even-site matching checks']+=expected_q
    for l,d in bank:
        if l<=(24 if tiny else 48):
            acc('whole single gadgets',l,[(0,l,bank[l,d])])
    for _ in range(80 if tiny else 420):
        start=rng.randrange(6); gs=[]
        for __ in range(rng.randrange(2,9)):
            l,d=rng.choice(lengths)
            if rng.randrange(4)==0:
                l,h=rng.choice(((2,bridge),(3,triangle)))
            else: h=bank[l,d]
            gs.append((start,l,h));start+=l+rng.randrange(-1,3)
        a,l,_=gs[-1];acc('whole random mixed chains',max(start,a+l)+rng.randrange(5),gs)
    for q in range(1,7 if tiny else 19):
        start=0; gs=[(0,3,triangle)];start=2
        for i in range(q):
            gs.append((start,2,bridge));start+=1
            l,d=(17,2) if i%2==0 else rng.choice(lengths)
            gs.append((start,l,bank[l,d]));start+=l-1
        acc('whole cocktail-party even cores',start+1,gs,q)
    for key in sorted(stat): print(key,stat[key])

if __name__=='__main__': main()
