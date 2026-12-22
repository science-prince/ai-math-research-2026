#!/usr/bin/env python3
"""Exact independent replay for the A259544 block and extension constructions."""
from fractions import Fraction
from itertools import combinations
from math import comb, gcd
from random import Random

def ratios(xs):
    records = [(0, 0)]
    for x in xs:
        records += [(s+x,k+1) for s,k in records]
    keys = set()
    for s,k in records[1:]:
        g = gcd(s,k)
        keys.add((s//g,k//g))
    return keys

def literal(xs):
    return {Fraction(sum(s),len(s)) for k in range(1,len(xs)+1)
            for s in combinations(xs,k)}

def good(xs):
    return len(ratios(xs)) == (1 << len(xs))-1

def merge(xs,ys):
    n,m = len(xs),len(ys)
    N = n+m
    A,B = max(xs),max(ys)
    L,H = N*n*A+1, N*m*B+1
    return tuple(xs)+tuple(L*(H+y) for y in ys)

def forbidden_new(xs):
    """Integer intersections of rational affine subset means, counting only x>max(xs)."""
    old = [(sum(u),len(u)) for k in range(len(xs)+1) for u in combinations(xs,k)]
    aff = [(0,s,k) for s,k in old if k] + [(1,s,k+1) for s,k in old]
    bad = set()
    tested = 0
    for (a,b,k),(c,d,l) in combinations(aff,2):
        den = a*l-c*k
        num = d*k-b*l
        if den == 0:
            assert num != 0
        elif num % den == 0 and num//den > max(xs):
            bad.add(num//den)
        tested += 1
    return bad,tested

def tree_levels(t):
    """Merge adjacent live blocks, carrying a lone final block at each level."""
    blocks = [1]*t
    j = 0
    while len(blocks)>1:
        j += 1
        last = len(blocks)%2
        pairs = [blocks[i]+blocks[i+1] for i in range(0,len(blocks)-last,2)]
        ceiling = (t+(1<<(j-1))-1)//(1<<(j-1))
        assert len(blocks) == ceiling
        assert len(pairs) == ceiling//2
        assert len(pairs) <= (t+(1<<j)-1)//(1<<j)
        assert all(1 <= s <= 1<<j for s in pairs)
        yield j, pairs
        blocks = pairs + (blocks[-1:] if last else [])
    assert blocks == [t]

def sharp_case(n):
    """Large shifts where the coefficient floor(n²/4) cannot be reduced."""
    k = (n+1)//2
    common_count = 2*k-n
    seed = tuple((2*n+1)**i-1 for i in range(n-1))
    assert good(seed)
    shift = 4*n*n*max(seed)+n
    cs = seed[:common_count]
    low = seed[common_count:k-1]
    hi = tuple(x+shift for x in seed[k-1:])
    old = cs + low + hi
    assert len(old)==n-1 and min(old)==0 and good(old)
    term = k*sum(hi) - (k+1)*sum(low) - sum(cs)
    assert k*(n-k)==n*n//4
    # Sizes k, k+1: the low set uses low+common, the other hi+common.
    u = Fraction(sum(low)+sum(cs)+term,k)
    v = Fraction(sum(hi)+sum(cs)+term,k+1)
    assert term>max(old) and u==v and not good(old+(term,))
    # Check exact slope/intercept at a second shift.
    shift2 = shift+1
    hi2 = tuple(x+shift2 for x in seed[k-1:])
    t2 = k*sum(hi2) - (k+1)*sum(low) - sum(cs)
    assert t2-term == n*n//4 and max(hi2)-max(hi)==1
    return (1<<n)-1

def main():
    seed = [xs for m in range(5) for u in combinations(range(1,9),m)
            if good(xs := (0,)+u)]
    assert all({Fraction(p,q) for p,q in ratios(s)}==literal(s) for s in seed)
    rng = Random(259544)
    pairs = [(x,y) for x in seed for y in seed] + [
        ((0,12,20,50,150,326,335,341,395),rng.choice(seed)) for _ in range(24)]
    fractions_checked = 0
    means_seen = 0
    for j,(x,y) in enumerate(pairs):
        merged = merge(x,y)
        assert min(merged)==0 and len(set(merged))==len(x)+len(y)
        assert max(merged)+1 <= (len(x)+len(y))**4*(max(x)+1)*(max(y)+1)
        assert good(merged)
        means_seen += (1<<len(merged))-1
        if j%47==0:
            fs = literal(merged)
            assert len(fs)==(1<<len(merged))-1
            assert fs=={Fraction(p,q) for p,q in ratios(merged)}
            fractions_checked += len(fs)
    print("good normalized seeds",len(seed),"block merges",len(pairs),
          "all produced means",means_seen,"literal fraction checks",fractions_checked)
    forbid = guard = 0
    for s in seed + [(0,1,3,7,15,31),(0,12,20,50,150,326,335,341,395)]:
        N = len(s)+1
        b,tested = forbidden_new(s)
        cutoff = N*N//4*max(s)
        assert all(x<=cutoff for x in b)
        assert good(s+(cutoff+1,))
        forbid += tested
        guard += len(b)
    sharp = sum(sharp_case(n) for n in range(3,15))
    print("affine pairs checked",forbid,"distinct forbidden values per seed summed",guard,
          "sharp shift families",12,"sharp-family subset fixtures",sharp)
    levels = merges = 0
    for t in list(range(1,301))+[511,512,513,1023,1024,1025,4095,4096,4097]:
        k = rng.randint(1,30)
        observed = 1
        reference = 1
        for j,layer in tree_levels(t):
            levels += 1
            merges += len(layer)
            for size in layer:
                observed *= (k*size)**4
            reference *= ((1<<j)*k)**(4*((t+(1<<j)-1)//(1<<j)))
        assert observed<=reference
    for J in range(1,65):
        d = (1<<J)
        assert sum(1<<(J-j) for j in range(1,J+1)) == d-1
        assert sum(j*(1<<(J-j)) for j in range(1,J+1)) == 2*d-J-2
    for n in range(2,1001):
        assert (n+1)*comb(n,n//2)>=1<<n
    print("balanced tree levels",levels,"exact merge maxima factors",merges,
          "geometric sum identities",128,"middle binomial checks",999)

if __name__ == "__main__":
    main()
