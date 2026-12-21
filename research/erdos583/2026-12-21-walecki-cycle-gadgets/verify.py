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

def verify(blocks,share=()):
    if not share: share=[False]*len(blocks)
    assert len(share)==len(blocks) and not share[-1]
    a=0; ass={}; old,new=Counter(),Counter()
    for i,b in enumerate(blocks):
        if isinstance(b,int):
            ops = compcycle(a,b); a+=b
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
    for n in range(2,25,2):
        for p in partitions(n):
            # Cycle-vs-path assignments within repeated equal-size blocks are symmetric.
            C=Counter(p); acc2=[[]]
            for d,t in C.items():
                acc2=[prev+[d]*r+[(1,)*(d-1)]*(t-r) for prev in acc2 for r in range(1+(t if d>2 else 0))]
            for bs in acc2: test(bs,'cycle/path mixed partitions')
    for ell in range(3,261):
        test([ell]+([()] if ell%2 else []),'all cycle lengths')
    rng=random.Random(583601)
    for i in range(1150):
        bs=[]
        N=0
        for j in range(rng.randint(1,18)):
            if rng.random()<0.6:
                p=tuple(rng.randrange(1,11) for _ in range(rng.randrange(0,9)))
                N+=1+sum(p)
            else:
                p=rng.randrange(3,51)
                N+=p
            bs.append(p)
        if N%2: bs.append(())
        rng.shuffle(bs)
        test(bs,'random decorated and cycle mixes')
    for j in range(750):
        bs=[]; share=[]; n=0
        for i in range(rng.randint(2,16)):
            b=rng.randrange(3,43) if rng.random()<0.8 else tuple(rng.randrange(1,11) for _ in range(rng.randrange(1,6)))
            bs.append(b)
            n+=b if isinstance(b,int) else 1+sum(b)
            share.append(rng.random()<0.66)
        share[-1]=False
        if (n-sum(share))%2:
            bs.append(())
            share.append(False)
        test(bs,'glued cycle and spine chains',share)
    for k,v in sorted(acc.items()): print(f'{k}: {v}')
if __name__=='__main__':
    main()
