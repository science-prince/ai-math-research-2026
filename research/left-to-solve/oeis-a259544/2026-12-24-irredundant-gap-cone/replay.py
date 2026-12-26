#!/usr/bin/env python3
"""Exact finite replay. No external packages or inputs."""
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import comb, factorial, gcd
from random import Random

def support_counts(s):
    """Independent count by step multiplicities and nonnegative bridges."""
    total = active = 0
    for a in range(1, s):
        for b in range(a, s):
            c = s-a-b
            if c < 0 or (c > 0 and a == b):
                continue
            u, v = b+c, -(a+c)
            w = b-a
            ways = factorial(s)//(factorial(a)*factorial(b)*factorial(c))
            @lru_cache(None)
            def pos(i,j,k):
                if i*u+j*v+k*w < 0:
                    return 0
                if i == j == k == 0:
                    return 1
                return ((pos(i-1,j,k) if i else 0) +
                        (pos(i,j-1,k) if j else 0) +
                        (pos(i,j,k-1) if k else 0))
            no = pos(a,b,c)
            denom = 2 if a == b else 1
            assert c==0 or denom==1
            assert ways % denom == (ways-2*no) % denom == 0
            total += ways//denom
            active += (ways-2*no)//denom
    equal = sum(comb(s,a)*comb(s-a,a) for a in range(1,(s-1)//2+1))
    assert 2*total == 3**s - 2**(s+1) + 1 - equal
    return total, active

def row_catalog(n):
    """Deduplicate from all exact subset-pair cross products."""
    subsets = [tuple(i for i in range(n) if m>>i&1) for m in range(1,1<<n)]
    catalogs = defaultdict(int)
    for A,B in combinations(subsets,2):
        aa,bb = len(A),len(B)
        v = tuple(bb*(i in A)-aa*(i in B) for i in range(n))
        d = gcd(*v)
        assert d > 0 and sum(v)==0
        r = tuple(sum(v[i+1:])//d for i in range(n-1))
        if next(x for x in r if x)<0:
            r = tuple(-x for x in r)
        catalogs[r] += 1
    return catalogs

def abs_collision_count(g):
    """Count collisions directly over exact reduced sums / sizes."""
    x=[0]
    for a in g:
        x.append(x[-1]+a)
    states=[(0,0)]
    for a in x:
        states += [(p+a,q+1) for p,q in states]
    k=0
    seen={}
    for p,q in states[1:]:
        z=gcd(p,q)
        key=(p//z,q//z)
        h=seen.get(key,0)
        k+=h
        seen[key]=h+1
    return k

def recover_weight(r):
    return (-r[0],)+tuple(r[i-1]-r[i] for i in range(1,len(r)))+(r[-1],)

def primitive_pair_basis(r):
    p = next(i for i,x in enumerate(r) if x>0)
    q = next(i for i,x in enumerate(r) if x<0)
    vectors=[(p,q)]
    vectors += [(i,q) if x>0 else (p,i) if x<0 else (i,None)
                for i,x in enumerate(r) if i not in (p,q)]
    assert len(vectors)==len(r)-1
    return vectors

def int_witness(r, pairbasis, coeffs):
    g=[0]*len(r)
    for (i,j),t in zip(pairbasis,coeffs):
        if j is None:
            g[i]+=t
        else:
            d=gcd(r[i],r[j])
            g[i]+=t*(-r[j]//d)
            g[j]+=t*(r[i]//d)
    assert min(g)>0 and sum(x*y for x,y in zip(g,r))==0
    return g

def mult(w):
    ss=sum(x!=0 for x in w)
    if len(set(x for x in w if x>0))==2 or len(set(x for x in w if x<0))==2:
        return 1
    if all(abs(x)<=1 for x in w):
        return 2**(len(w)-ss)+2
    return 3

def main():
    tab={n:support_counts(n) for n in range(2,13)}
    assert [tab[n][1] for n in range(2,9)]==[0,1,9,37,158,530,1847]
    for n in range(2,13):
        total=sum(comb(n,s)*tab[s][0] for s in range(2,n+1))
        active=sum(comb(n,s)*tab[s][1] for s in range(2,n+1))
        print(f"support n={n} H={tab[n][0]} G={tab[n][1]} total={total} active={active}",flush=True)
    checksum=sha256()
    rng=Random(259544)
    for n in range(3,9):
        rows=row_catalog(n)
        by_s=Counter()
        active_s=Counter()
        mixed=[r for r in sorted(rows) if min(r)<0]
        mxspan=retry=0
        classes=Counter()
        for r,m in rows.items():
            w=recover_weight(r)
            s=sum(x!=0 for x in w)
            assert sum(w)==0 and gcd(*w)==1 and m==mult(w)
            by_s[s]+=1
            if min(r)<0:
                active_s[s]+=1
        for s in range(2,n+1):
            assert by_s[s]==comb(n,s)*tab[s][0]
            assert active_s[s]==comb(n,s)*tab[s][1]
        for r in mixed:
            tr=primitive_pair_basis(r)
            for attempt in range(1,1001):
                g=int_witness(r,tr,[rng.randint(1,4*len(mixed)) for _ in tr])
                if abs_collision_count(g)==rows[r]:
                    break
            else:
                raise AssertionError(("failed to isolate",n,r))
            retry+=attempt-1
            common=gcd(*g)
            g=[x//common for x in g]
            assert abs_collision_count(g)==rows[r]
            mxspan=max(mxspan,sum(g))
            classes[rows[r]]+=1
            checksum.update(("|".join(map(str,(n,*r,*g,rows[r])))+"\n").encode())
        print(f"n={n}: pair rows={len(rows)} isolated={len(mixed)} retries={retry} max_span={mxspan} multiplicities={dict(sorted(classes.items()))}",flush=True)
    assert checksum.hexdigest() == "56c624dfc62abfad0a9e995a1ee37c541f293cb4926ce1c2c6351e0e2031a6a4"
    print("witness SHA256",checksum.hexdigest())

if __name__ == "__main__":
    main()
