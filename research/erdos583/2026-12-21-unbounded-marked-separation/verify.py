#!/usr/bin/env python3
"""Exact replay: ordinary nonwrapping prefix grafts and literal global edge inventories."""
from itertools import combinations, pairwise
from random import Random
from collections import Counter, deque

def edge(x,y):
    assert x != y
    return (x,y) if x<y else (y,x)

def edges(seq):
    seq=list(seq)
    e={edge(x,y) for x,y in pairwise(seq)}
    assert len(seq)==len(set(seq)) and len(e)==len(seq)-1
    return e

def zig(r,length):
    return tuple(r+(j//2 if j%2==0 else -(j+1)//2) for j in range(length))

def clip(L,r):
    return zig(r,1+min(2*r,2*(L-r)-1))

def eo(s,i,q):
    return (2*i, (q-2*i)%(2*s))

def base(s, offset):
    assert s>=2
    L=2*s
    r,t=s-1-offset,s-offset
    q=(2*t-1)%L
    p=s//2 if offset==0 else (s-1)//2
    E=lambda i:eo(s,i,q)[0]
    O=lambda i:eo(s,i,q)[1]
    tab={}
    if offset==0:
        # cut the two whole-block even-sum paths at the central parity bridge
        assert sorted((E(p),O(p)))==[r,t]
        qa=[E(0)]+[v for i in range(1,p) for v in (O(i),E(i))]+[O(p)]
        qb=[E(p)]+[v for i in range(p+1,s) for v in (O(i),E(i))]
        assert qb[-1]==L-2
        tab[r]=(clip(L,r),tuple(qb))
        tab[t]=(clip(L,t),tuple(reversed(qa)))
        hi=None
    else:
        assert s>=3 and sorted((E(p),O(p)))==[r,t]
        assert (E(s-1),O(s-1))==(L-2,L-1)
        qa=[E(s-1)]+[v for i in range(p) for v in (O(i),E(i))]+[O(p)]
        qb=[E(p)]+[v for i in range(p+1,s-1) for v in (O(i),E(i))]
        assert qb[-1]==L-4
        tab[r]=(clip(L,r),tuple(qb))
        tab[t]=(clip(L,t),tuple(reversed(qa)))
        tab[r+s]=(clip(L,r+s),(O(s-1),E(s-2)))
        tab[t+s]=(clip(L,t+s),(E(s-1),))
        hi=2*s-2
    f={e for e in combinations(range(L),2) if sum(e)%L in ((2*r)%L,(2*t)%L)}
    even=[e for e in f if not e[0]%2]
    odd=[e for e in f if e[0]%2]
    assert len(even)==len(odd)==s-1
    f.add(edge(r,t))
    f.add(edge(0,L-1) if hi is None else edge(hi,hi+1))
    return tab,f

def grow(tab,f,x,z):
    # Replace the missing edge x,x+1 by the two edges of its new subdivision.
    assert edge(x,x+1) in f and (x+z)%2==1
    root=(x+z+1)//2
    i=2*abs(z-root)-int(z<root)
    # When z is below root its index is 2*(root-z)-1; else even.
    old=zig(root,i+2)
    assert old[-2]==z and sorted((old[-3],old[-1]))==[x,x+1]
    if root in tab:
        old0,new0=tab[root]
        assert old0==old[:-2] and new0[-1]==old[-3] and old[-1] not in new0
        tab[root]=(old,new0+(old[-1],))
    else:
        tab[root]=(old,old[:-2]+(old[-1],))
    f.remove(edge(x,x+1))
    f.update((edge(x,z),edge(x+1,z)))

def make(L,d):
    if L%2:
        s=(L-1)//2
        assert L>=5 and (d==s or L>=7 and L%4==3 and d==s-1)
        if d==s-1:
            tab,f=base(s,1)
            grow(tab,f,s-2,2*s)
            lo=0
        else:
            tab,f=base(s,0)
        if d==s and s%2:
            grow(tab,f,s-1,-1)
            lo=-1
        elif d==s:
            grow(tab,f,s-1,2*s)
            lo=0
    elif d==2:
        assert L>=6
        tab,f=base(L//2,1)
        lo=0
    else:
        assert L>=8 and L%4==0 and d==L//2
        s=L//2-1
        tab,f=base(s,1)
        grow(tab,f,s-2,2*s)
        grow(tab,f,2*s-2,-1)
        lo=-1
    tab={r-lo:(tuple(x-lo for x in P),tuple(x-lo for x in Q)) for r,(P,Q) in tab.items()}
    f={edge(x-lo,y-lo) for x,y in f}
    return tab,f

def audit(L,d,tab,f):
    universe=set(range(L))
    old,new=set(),set()
    for r,(P,Q) in tab.items():
        assert P==zig(r,len(P)) and 2<=len(P) and set(P)<=universe
        assert Q[-1]==P[-1] and set(Q)<=set(P)
        ep,eq=edges(P),edges(Q)
        assert not (old&ep) and not (new&eq)
        old.update(ep);new.update(eq)
    assert new<=old and old-new==f
    A=[[] for _ in range(L)]
    for a,b in f:
        A[a].append(b);A[b].append(a)
    assert all(len(B)==2 for B in A)
    D={0:0}; q=deque([0])
    while q:
        a=q.popleft()
        for b in A[a]:
            if b not in D:D[b]=D[a]+1;q.append(b)
    assert len(D)==L and D[L-1]==d

def assembly(N,gs,fixturebank):
    assert N%2==0
    allold=set();allq=set();F=set();tab={}
    for a,L,d in gs:
        loc,his=fixturebank[L,d]
        for P,Q in loc.values():
            p=tuple(a+i for i in P);q=tuple(a+i for i in Q)
            assert a<=min(p)<=max(p)<a+L<=N and p[0] not in tab
            ep,eq=edges(p),edges(q)
            assert not allold&ep and not allq&eq
            allold.update(ep);allq.update(eq);tab[p[0]]=(p,q)
        this={edge(a+x,a+y) for x,y in his}
        assert not F&this
        F.update(this)
    assert allold-allq==F
    got=set();paths=0
    for r in range(N//2):
        row=tuple(x%N for x in zig(r,N))
        P1,Q1=tab.get(r, (row[:1],row[:1]))
        P2,Q2=tab.get(r+N//2, (row[-1:],row[-1:]))
        lo,hi=len(P1)-1,N-len(P2)
        assert P1==row[:lo+1] and P2==tuple(reversed(row[hi:])) and lo<=hi
        p=Q1[:-1]+row[lo:hi+1]+tuple(reversed(Q2[:-1]))
        ep=edges(p)
        assert not got&ep and not F&ep
        if ep:paths+=1
        got.update(ep)
    assert paths==N//2 and len(got)+len(F)==N*(N-1)//2
    return len(got)

def main():
    bank={};ct=Counter()
    for L in range(5,603):
        for d in ([L//2]+([L//2-1] if L%4==3 else []) if L%2 else [2]+([L//2] if L%4==0 else [])):
            tab,f=make(L,d);audit(L,d,tab,f);bank[L,d]=(tab,f)
            ct[('local odd antipodal' if d==L//2 else 'local odd near-antipodal') if L%2 else ('local even distance two' if d==2 else 'local quadruple antipodal')]+=1
    for (L,d) in bank:
        if L<=176:
            N=L+L%2
            ct['surviving edges']+=assembly(N,[(0,L,d)],bank);ct['single whole-order fixtures']+=1
    rng=Random(5837901)
    cases=[(L,d) for (L,d) in bank if L<=39]
    for j in range(360):
        gs=[];a=rng.randrange(6)
        for i in range(rng.randrange(2,11)):
            L,d=rng.choice(cases);gs.append((a,L,d))
            a+=L-rng.randrange(2)+rng.randrange(3)
        a=max(a,gs[-1][0]+gs[-1][1])+rng.randrange(6)
        ct['surviving edges']+=assembly(a+a%2,gs,bank);ct['disjoint or one-vertex-junction mixtures']+=1
    for k in sorted(ct):print(k,ct[k])

if __name__=='__main__':
    main()
