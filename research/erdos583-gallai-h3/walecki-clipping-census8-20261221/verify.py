#!/usr/bin/env python3
"""Independent path and edge verifier for the clique-star and terminal-clip constructions."""
import argparse
from collections import Counter
from itertools import combinations, permutations
from random import Random

def unordered(a, b):
    assert a != b
    return (a,b) if a<b else (b,a)

def path_edges(p):
    return [unordered(a,b) for a,b in zip(p,p[1:])]

def zig(l, i):
    return tuple((i + t//2) % (2*l) if t%2 == 0 else (i-t//2-1) % (2*l)
                 for t in range(2*l))

def standard_star(n, d, trims=()):
    assert n % 2 == 0 and 2 <= n and 0 <= d < n
    m=n//2
    if d==n-1:
        assert not trims
        return list(zig(m,i) for i in range(1,m+1)), set(range(n-1))
    if d==n-2:
        assert not trims
        rows = list(zig(m,i) for i in range(1,m+1))
        assert rows[-1][-2:] == (n-1,0)
        rows[-1] = rows[-1][:-1]
        return [p for p in rows if len(p) >= 2],set(range(1,n-1))
    l=m-1
    s=max(d-l,0)
    assert l>=1 and 0<=s<l
    w,x=2*l,2*l+1
    trims=set(trims)
    assert trims <= set(range(1,l+1))
    rows=[]
    for i in range(1,l+1):
        r=zig(l,i)
        if i<=s:
            p=(r[0],w,r[-1],x)+r[1:-1]
            assert p[:2] == (i,w)
            if i in trims:
                p=p[1:]
        else:
            p=((x,) if i<=d else ()) + r[1:] + (w,r[0])
            assert p[-2:] == (w,i)
            if i in trims:
                p=p[:-1]
        rows.append(p)
    rows.append(tuple(range(l+s+1)))
    S=set(range(min(l,d))) | set(range(l+1,d+1))
    assert len(S)==d
    return rows,S

def check_edges(n, paths, expected, target_count):
    assert len(paths) == target_count,(n,paths)
    seen=Counter()
    for p in paths:
        assert len(p)>=2 and len(p)==len(set(p)) and all(0<=v<n for v in p),(n,p)
        seen.update(path_edges(p))
    assert set(seen)==expected,(n,expected-set(seen),set(seen)-expected)
    assert all(v==1 for v in seen.values()), (n,seen)
    return len(seen)

def independently_expected(n, S, trims):
    x,w=n-1,n-2
    return { (a,b) for a,b in combinations(range(n),2)
             if (b<x or a in S) and not (b==w and a in trims) }

def check(n,d,trims=(), S_actual=None, rng=None):
    paths,S=standard_star(n,d,trims)
    E=independently_expected(n,S,set(trims))
    if S_actual is not None:
        assert not trims and rng is not None
        B=list(S_actual); C=list(set(range(n-1))-S_actual)
        rng.shuffle(B); rng.shuffle(C)
        R=dict(zip(sorted(S),B))|dict(zip(sorted(set(range(n-1))-S),C))|{n-1:n-1}
        paths=[tuple(R[v] for v in p) for p in paths]
        E=independently_expected(n,S_actual,set())
    k=0 if n==2 and d==0 else n//2
    out=check_edges(n,paths,E,k)
    if d>0:
        degree=Counter(v for e in E for v in e)
        assert max(degree.values())==n-1 and (max(degree.values())+1)//2==k
    return out

def examples():
    # For the source-doc discrepancy: the numeric cyclic order itself is Hamiltonian
    # although the three starred nonedges at 0 cannot fit any spanning cycle.
    E=set(combinations(range(8),2))-{(0,3),(0,4),(0,5)}
    assert len(E)==25 and all(unordered(t,(t+1)%8) in E for t in range(8))
    c=0
    for tail in permutations(range(1,8)):
        S=(0,)+tail
        cyc={unordered(S[j],S[(j+1)%8]) for j in range(8)}
        assert not {(0,3),(0,4),(0,5)}<=cyc
        c+=1
    print(f"scope discrepancy: {c:,} cyclic orders (0 fixed) verified; graph is Hamiltonian")
    # Independently reproduce the old leaf obstruction of restricting each original
    # complete-graph row to maximal runs without repartition.
    E=set(combinations(range(1,8),2))|{(0,1)}
    counts=Counter()
    base=[zig(4,i) for i in range(1,5)]
    for tail in permutations(range(1,8)):
        lab=(0,)+tail
        r=0
        for p in base:
            prev=False
            for u,v in zip(p,p[1:]):
                has=unordered(lab[u],lab[v]) in E
                r+=has and not prev
                prev=has
        counts[r]+=1
    assert min(counts)==6 and max(counts)==7 and sum(counts.values())==5040
    print("old Walecki maximal-run obstruction on K7+leaf:",dict(sorted(counts.items())))
    rows,S=standard_star(8,1)
    assert S=={0}
    print("new 4 paths for K7 plus leaf adjacent to 0:",rows)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--max-even",type=int,default=96)
    ap.add_argument("--exhaustive-trim-l",type=int,default=7)
    args=ap.parse_args()
    assert args.max_even>=8
    rng=Random(583)
    cases=edges=0
    for n in range(2,args.max_even+1,2):
        for d in range(n):
            edges+=check(n,d)
            cases+=1
    print(f"canonical degrees: {cases:,} cases, {edges:,} unordered edges checked")
    cases=edges=0
    for n in range(2,13,2):
        for mask in range(1,1<<(n-1)):
            S={b for b in range(n-1) if mask>>b & 1}
            edges+=check(n,len(S),S_actual=S,rng=rng)
            cases+=1
    for _ in range(200):
        n=2*rng.randint(2,args.max_even//2)
        S=set(rng.sample(range(n-1),rng.randint(1,n-1)))
        edges+=check(n,len(S),S_actual=S,rng=rng)
        cases+=1
    print(f"relabeled stars: {cases:,} cases, {edges:,} unordered edges checked")
    cases=edges=0
    for l in range(1,args.exhaustive_trim_l+1):
        n=2*l+2
        for d in range(1,2*l):
            for mask in range(1<<l):
                B={b+1 for b in range(l) if mask>>b & 1}
                edges+=check(n,d,B)
                cases+=1
    for _ in range(200):
        l=rng.randint(1,args.max_even//2-1)
        n=2*l+2; d=rng.randint(1,2*l-1)
        B=set(rng.sample(range(1,l+1),rng.randint(0,l)))
        edges+=check(n,d,B)
        cases+=1
    print(f"second-center terminal clips: {cases:,} cases, {edges:,} unordered edges checked")
    examples()

if __name__=="__main__":
    main()
