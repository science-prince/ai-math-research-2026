#!/usr/bin/env python3
"""Independent exact edge-inventory checks for adjacent marked cycle ports."""
from collections import Counter
from itertools import combinations, pairwise
from random import Random

def ed(x,y):
    assert x!=y
    return (min(x,y),max(x,y))

def pairs(path):
    return [ed(a,b) for a,b in pairwise(path)]

def zig(r,n):
    # Recurrence rather than the closed formulas in the proof/Lean.
    p=[r]
    for j in range(1,n):
        p.append(p[-1]+(j if j%2==0 else -j))
    return tuple(p)

def clip(n):
    return [(r,zig(r,1+min(2*r,2*(n-r)-1))) for r in range(1,n)]

NINE_Q={1:(2,),2:(1,3,0,2,4),3:(4,3,5,2,1,0,6),4:(5,0,7,1,4,6,8),
        5:(3,2,6,5,8,1),6:(6,7,4,8,3),7:(8,7,5),8:(7,)}

def long_spec(k):
    assert k>=3
    K,P,C,V,T=(zig(k,2*k+1),zig(k+1,2*k+3),zig(k+2,2*k+2),zig(2*k,4*k+1),zig(2*k+1,4*k))
    t,M=2*k+1,4*k
    def head(p,x):
        return p[:p.index(x)+1]
    return ((K,head(K,1)+(t-1,)),
            (P,head(C,t-1)+(2,t,0,t+1)),
            (C,head(P,3)+(t-1,t+1,2,t-2,1)),
            (V,(t,3,t-2,0,M-1,1,M)),
            (T,head(V,1)))

def target(k):
    # Use the old B-seed cycle before the 0<->1 transposition.
    t=2*k+1
    p=(t,0)+zig(t,4*k)[2:]+(t-1,t)
    r={0:1,1:0}
    return tuple(r.get(x,x) for x in p)

def local(L):
    k,z=divmod(L,4)
    if z in (0,3): # previously verified adjacent templates
        s=L//2
        t=s//2 if z==0 else (3*s+1)//2
        return ((zig(s,L),zig(t,s)),(zig(t,s+1),(s,)))
    if L==5: # old exceptional single adjacent seed
        r,t=k+1,2*k+1
        return ((zig(r,2*k+3),zig(r,2*k-1)+(2*k+2,)), (zig(t,4*k),(t,1)))
    if L==9:
        return tuple((p,NINE_Q[r]) for r,p in clip(9))
    if z==1:
        return long_spec(k)
    def reflect(r,m):
        q=[r]
        for j in range(m):
            q.append(4*k-1+2*(j%2)-q[-1])
        return tuple(q)
    return ((zig(2*k,4*k+1),reflect(2*k,2*k)),(zig(2*k+1,4*k+2),reflect(2*k+1,2*k-1)))

def validate(L,ops,iscycle=True):
    roots=set()
    old,new=Counter(),Counter()
    for p,q in ops:
        assert p[0] not in roots and len(p)>1 and len(q)>0
        roots.add(p[0])
        assert p==zig(p[0],len(p)) and p[-1]==q[-1]
        assert len(p)==len(set(p)) and len(q)==len(set(q))
        assert set(q)<=set(p) and set(p)<=set(range(L))
        old.update(pairs(p));new.update(pairs(q))
    assert all(v==1 for v in old.values()) and all(v==1 for v in new.values())
    assert new<=old
    F=set(old-new)
    if not iscycle:
        assert L==2 and F=={(0,1)}
        return F
    seen={0}; stack=[0]; adj={x:set() for x in range(L)}
    for a,b in F:
        adj[a].add(b);adj[b].add(a)
    assert len(F)==L and all(len(a)==2 for a in adj.values())
    assert (0,L-1) in F
    while stack:
        u=stack.pop()
        for v in adj[u]-seen:
            seen.add(v);stack.append(v)
    assert seen==set(range(L))
    if L%4==1 and L>=9:
        assert F==set(pairs(target(L//4)))
    return F

def assemble(blocks):
    # A block is (kind, number of labels); successive blocks share only one
    # endpoint, even when they are two cycles rather than cycle/bridge.
    N=1+sum(L-1 for kind,L in blocks)
    N+=N%2
    ops={}; F=set(); a=0
    for kind,L in blocks:
        part=local(L) if kind=='cycle' else (((1,0),(0,)),)
        f=validate(L,part,kind=='cycle')
        for p,q in part:
            r=p[0]+a
            assert r not in ops
            ops[r]=(tuple(a+x for x in p),tuple(a+x for x in q))
        g={(a+x,a+y) for x,y in f}
        assert not F&g
        F|=g
        a+=L-1
    actual=Counter()
    both=both_nonempty=pins=rows=0
    for r in range(N//2):
        p=tuple(x%N for x in zig(r,N))
        left,lq=ops.get(r,((p[0],),(p[0],)))
        right,rq=ops.get(r+N//2,((p[-1],),(p[-1],)))
        assert left==p[:len(left)] and right==p[-len(right):][::-1]
        mid=p[len(left)-1:N+1-len(right)]
        assert mid and lq[-1]==mid[0] and rq[-1]==mid[-1]
        both+=len(left)>1 and len(right)>1
        both_nonempty+=len(lq)>1 and len(rq)>1
        pins+=len(mid)==1 and len(left)>1 and len(right)>1
        q=lq[:-1]+mid+rq[-2::-1] if len(rq)>1 else lq[:-1]+mid
        assert len(set(q))==len(q)
        rows+=len(q)>1
        actual.update(pairs(q))
    assert rows<=N//2
    assert all(j==1 for j in actual.values()) and set(actual)==set(combinations(range(N),2))-F
    return len(actual),both,both_nonempty,pins

def main():
    for L in range(3,1003):
        validate(L,local(L))
    print('Adjacent exact local lengths 3..1002:',1000,'new residue:',249)
    counts=Counter()
    def test(name,b):
        e,t,u,p=assemble(b)
        counts[name]+=1
        counts['actual edges']+=e
        counts['double-ended rows']+=t
        counts['double-ended receivers']+=u
        counts['single shared pins']+=p
    for L in range(3,151):
        test('single cycle',( ('cycle', L), ))
    for L in (9,13,17,21,25,33,49,65):
        for K in (3,4,5,6,7,8,9,13,17,21):
            test('new residue glued directly', (('cycle',L),('cycle',K)))
            test('new residue across bridge', (('cycle',K),('bridge',2),('cycle',L)))
    rng=Random(583_1221)
    for i in range(360):
        blocks=[]
        for j in range(rng.randrange(1,8)):
            if rng.random()<.25:
                blocks.append(('bridge',2))
            else:
                blocks.append(('cycle',rng.choice([3,4,5,6,7,8,9,13,17,21,25,29,33])))
        # Require a new residue in every randomized chain.
        blocks.insert(rng.randrange(len(blocks)+1),('cycle',rng.randrange(9,38,4)))
        test('random mixed chains',blocks)
    for name,count in sorted(counts.items()): print(name,count)

if __name__=='__main__':
    main()
