#!/usr/bin/env python3
from collections import Counter, defaultdict
from itertools import pairwise
import random

def zz(r, steps, n=None):
    a = [r + ((j//2) if j%2 == 0 else -((j+1)//2)) for j in range(steps+1)]
    return [v % n for v in a] if n is not None else a

def edges(path):
    return [tuple(sorted(t)) for t in pairwise(path)]

def compcycle(a, ell):
    assert ell >= 3
    k, z = divmod(ell,4)
    if z in (0,3):
        s = ell//2
        r, t = s, (s//2 if z == 0 else (3*s+1)//2)
        spec = [(zz(r,ell-1), zz(t,s-1)), (zz(t,s), [r])]
    elif z == 1:
        r, t = k+1, 2*k+1
        spec = [(zz(r,2*k+2), zz(r,2*k-2)+[2*k+2]), (zz(t,4*k-1), [t,1])]
    else:
        r,t=2*k,2*k+1
        def move(start, steps):
            p=[start]
            for j in range(steps):
                p.append(4*k-1+2*(j%2)-p[-1])
            return p
        spec = [(zz(r,4*k), move(r,2*k)), (zz(t,4*k+1), move(t,2*k-1))]
    R,N=Counter(),Counter()
    for p,q in spec:
        assert set(p) <= set(range(ell))
        assert len(p)==len(set(p)) and len(q)==len(set(q))
        assert p[-1]==q[-1] and set(q)<=set(p)
        assert not (set(q[:-1]) & {0,ell-1})
        R.update(edges(p)); N.update(edges(q))
    assert all(v==1 for v in R.values()) and all(v==1 for v in N.values())
    assert N <= R
    E = list((R-N).elements())
    assert len(E)==ell
    adj=defaultdict(set)
    for u,v in E:
        adj[u].add(v); adj[v].add(u)
    assert set(adj)==set(range(ell)) and all(len(s)==2 for s in adj.values())
    seen={0}; stack=[0]
    while stack:
        for v in adj[stack.pop()]-seen:
            seen.add(v); stack.append(v)
    assert len(seen)==ell
    return [(list(map(lambda v:v+a,p)),list(map(lambda v:v+a,q))) for p,q in spec]

def spines(a, lengths):
    spec=[]
    for d in lengths:
        assert d > 0
        p=zz(a+(d+1)//2,d)
        assert set(p)==set(range(a,a+d+1))
        assert set(p[-2:])=={a,a+d}
        spec.append((p,[p[-1]]))
        a+=d
    return spec


def local_prefix(L,r):
    return zz(r,min(2*r,2*(L-r)-1))

def check_local(L,spec,G):
    old=Counter();new=Counter()
    for P,Q in spec:
        assert P==zz(P[0],len(P)-1)
        assert all(0<=x<L for x in P)
        assert Q[-1]==P[-1] and set(Q)<=set(P) and len(Q)==len(set(Q))
        old.update(edges(P));new.update(edges(Q))
    assert all(x==1 for x in new.values()) and set(new)==G
    assert all(x==1 for x in old.values())
    assert set(old)=={(a,b) for b in range(L) for a in range(b)}
    assert new<=old

def star(L):
    assert 1<=L
    c=0 if L%2 else 1
    allP=[local_prefix(L,r) for r in range(L)]
    donors={}
    for r,P in enumerate(allP):
        if c not in P or P[0]==c:
            continue
        i=P.index(c)
        assert 0<i<len(P)-1
        aa,bb=sorted((P[i-1],P[i+1]))
        assert bb==aa+1 and bb not in donors
        assert allP[bb][:2]==[bb,aa]
        donors[bb]=r
    spec=[]
    for r,P in enumerate(allP):
        Q=P[1:] if r in donors else P[:]
        if len(P)>1 and c in Q:
            assert Q[-1]!=c
            Q.remove(c)
        spec.append((P,Q))
    check_local(L,spec,{(a,b) for b in range(L) for a in range(b) if a!=c and b!=c})
    return spec,c

def cliques_with_padding(L,qs):
    assert min(qs,default=0)>=0 and sum(qs)<=L
    Hs=[q+(q%2!=L%2) for q in qs]
    assert sum(Hs)<=L
    d=0; slots={}; S=[]
    for q,H in zip(qs,Hs):
        if H==0:
            continue
        if H==q:
            pqs=[(local_prefix(H,r),local_prefix(H,r)) for r in range(H)]
            active=set(range(H))
        else:
            pqs,c=star(H);active=set(range(H))-{c}
        if L%2==0: assert d%2==0
        def T(i):
            return d+(H-1-i if L%2 and d%2 else i)
        S.append({T(u) for u in active});assert len(S[-1])==q
        for P,Q in pqs:
            if len(Q)==1:
                continue
            X=[T(x) for x in Q]
            e=X[-1]
            side=max(X)==e
            assert side or min(X)==e
            assert (e,side) not in slots
            slots[e,side]=X
        d+=H
    req={(a,b) for C in S for b in C for a in C if a<b}
    spec=[]
    for r in range(L):
        P=local_prefix(L,r)
        f=P[-1]
        if len(P)>1:
            key=(f,f==max(P))
            Q=slots.pop(key,[f])
        else: Q=[f]
        spec.append((P,Q))
    assert not slots
    check_local(L,spec,req)
    return spec

def verify(blocks,share=()):
    if not share: share=[False]*len(blocks)
    assert len(share)==len(blocks) and not share[-1]
    a=0; ass={}; old,new=Counter(),Counter()
    for i,b in enumerate(blocks):
        if isinstance(b,int):
            ops = compcycle(a,b); a+=b
        elif b and isinstance(b[0],str):
            mode,L,*arg=b
            S=star(L)[0] if mode=='star' else cliques_with_padding(L,arg[0])
            ops=[([x+a for x in P],[x+a for x in Q]) for P,Q in S if len(P)>1]
            a+=L
        else:
            ops = spines(a,b); a+=1+sum(b)
        for p,q in ops:
            u=p[0]
            assert u not in ass
            ass[u]=(p,q)
            old.update(edges(p));new.update(edges(q))
        if share[i]: a-=1
    assert a%2==0 and a>0
    n=a; k=n//2
    assert all(v==1 for v in old.values()) and all(v==1 for v in new.values()) and new<=old
    F=set(old-new); complete={(i,j) for j in range(n) for i in range(j)}
    present=Counter()
    two_receiver=0; both_ends=0; empty=0
    for r in range(k):
        full=zz(r,n-1,n); assert zz(r+k,n-1,n)==full[::-1]
        lp,lq=ass.get(r,([full[0]],[full[0]]))
        rp,rq=ass.get(r+k,([full[-1]],[full[-1]]))
        assert lp==full[:len(lp)] and rp==full[::-1][:len(rp)]
        two_receiver+=len(lq)>1 and len(rq)>1
        both_ends+=len(lp)>1 and len(rp)>1
        inside=full[len(lp)-1:n-len(rp)+1]
        assert inside
        rep=lq[:-1]+inside+rq[:-1][::-1]
        assert len(rep)==len(set(rep))
        empty+=len(rep)==1
        present.update(edges(rep))
    assert set(present)==complete-F and all(v==1 for v in present.values())
    return len(present), two_receiver, both_ends, empty

def partitions(n, lo=1):
    if not n:
        yield ()
    for i in range(lo,n+1):
        for p in partitions(n-i,i):
            yield (i,)+p

def main():
    acc=Counter()
    def test(bs,kind,share=()):
        e,u,v,w=verify(bs,share)
        acc[kind]+=1;acc['edges']+=e;acc['both receive']+=u;acc['both trim']+=v;acc['empty paths']+=w

    for L in range(1,63):
        test([('star',L)]+([()] if L%2 else []),'arbitrary star blocks')
    for L in range(1,36):
        for q in range(L+1):
            test([('split',L,(q,))]+([()] if L%2 else []),'complete split block size pairs')
    for L in (63,64,85,86,121,122,201,202,299,300):
        test([('star',L)]+([()] if L%2 else []),'arbitrary star blocks')
        for q in (0,1,2,L//2,L-2,L-1,L):
            test([('split',L,(q,))]+([()] if L%2 else []),'complete split block size pairs')
    for L in range(2,21):
        for part in partitions(L):
            for t in range(len(part)+1):
                qs=part[t:]
                if sum(x+(x%2!=L%2) for x in qs)>L: continue
                test([('split',L,qs)]+([()] if L%2 else []),'padded ordered-clique profiles')
    rng=random.Random(583603)
    for j in range(480):
        bs=[]; share=[]; n=0
        for i in range(rng.randint(1,11)):
            x=rng.randrange(4)
            if x==0:
                b=rng.randrange(3,33); L=b
            elif x==1:
                b=tuple(rng.randrange(1,9) for _ in range(rng.randrange(1,5))); L=1+sum(b)
            elif x==2:
                L=rng.randrange(2,36); b=('star',L)
            else:
                qs=tuple(rng.randrange(2,19) for _ in range(rng.randrange(1,4)))
                p=rng.randrange(2)
                L=sum(q+(q%2!=p) for q in qs)
                L+=((L%2)!=p)+2*rng.randrange(4)
                b=('split',L,qs)
            bs.append(b); n+=L; share.append(rng.random()<0.5)
        share[-1]=False
        if (n-sum(share))%2:
            bs.append(());share.append(False)
        test(bs,'glued and disjoint mixed stars/splits/cycles/spines',share)
    for k,v in sorted(acc.items()): print(f'{k}: {v}')
if __name__=='__main__':
    main()
