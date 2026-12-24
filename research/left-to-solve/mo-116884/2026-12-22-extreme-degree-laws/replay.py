#!/usr/bin/env python3
"""Exact integer replays for the finite ingredient of the MO 116884 limits.

Brute adjacency-board enumeration and independent crossing-block coefficient
assembly. Then uncolored-vs-ordered-cut enumeration on 2,4,6 labelled vertices.
Last diagnostic uses exact binomial integers; decimal ratios are display only.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import ceil, comb, floor, log, pi, sqrt
from random import Random


@lru_cache(maxsize=None)
def ordinary_poly(n):
    return tuple(comb(n, j) for j in range(n + 1))


@lru_cache(maxsize=None)
def constrained_poly(n, shared, lo, hi):
    return tuple(comb(n, j) if lo <= shared + j <= hi else 0 for j in range(n + 1))


def mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, u in enumerate(p):
        if u:
            for j, v in enumerate(q):
                if v:
                    r[i+j] += u * v
    return r


def assembly(a, b, ra, cb, unexposed=True):
    """Exact coefficient count. Only the first len(ra) rows/len(cb) cols selected."""
    u, v = len(ra), len(cb)
    total = [0] * (a*b + 1 if unexposed else a*b - (a-u)*(b-v) + 1)
    for mask in range(1 << (u*v)):
        cr = [sum((mask >> (i*v+j)) & 1 for j in range(v)) for i in range(u)]
        cc = [sum((mask >> (i*v+j)) & 1 for i in range(u)) for j in range(v)]
        poly = (1,)
        for shared, (lo, hi) in zip(cr, ra):
            poly = mul(poly, constrained_poly(b-v, shared, lo, hi))
        for shared, (lo, hi) in zip(cc, cb):
            poly = mul(poly, constrained_poly(a-u, shared, lo, hi))
        if unexposed:
            poly = mul(poly, ordinary_poly((a-u)*(b-v)))
        shift = mask.bit_count()
        for k, val in enumerate(poly):
            total[shift+k] += val
    return tuple(total)


def signatures(a, b):
    """Independent whole-board path, no use of crossing-block splitting."""
    hist = Counter()
    bmask = (1 << b) - 1
    columns = [sum(1 << (i*b+j) for i in range(a)) for j in range(b)]
    for adj in range(1 << (a*b)):
        rr = tuple(((adj >> (i*b)) & bmask).bit_count() for i in range(a))
        cc = tuple((adj & bitset).bit_count() for bitset in columns)
        hist[rr, cc, adj.bit_count()] += 1
    return hist


def classify(a, b, hist, ra, cb):
    count = [0] * (a*b+1)
    for (r, c, k), mult in hist.items():
        for i, (lo, hi) in enumerate(ra):
            if not lo <= r[i] <= hi:
                break
        else:
            for j, (lo, hi) in enumerate(cb):
                if not lo <= c[j] <= hi:
                    break
            else:
                count[k] += mult
    return tuple(count)


def check_strips():
    cases = slots = boards = unique = 0
    rng = Random(116884)
    for a, b in product(range(1,5), repeat=2):
        hist = signatures(a,b)
        boards += 1 << (a*b)
        unique += len(hist)
        tests = set()
        for u, v in product(range(a+1),range(b+1)):
            tests.add((((0,b),)*u, ((0,a),)*v))
            for regime in range(14):
                def constraints(m, k):
                    vals = []
                    for _ in range(k):
                        c = rng.randrange(m+2)
                        if regime == 0:
                            vals.append((m,m))
                        elif regime == 1:
                            vals.append((0,0))
                        elif regime % 3 == 0:
                            vals.append((0,c))
                        elif regime % 3 == 1:
                            vals.append((c,m))
                        else:
                            vals.append((c,c))
                    return tuple(vals)
                tests.add((constraints(b,u), constraints(a,v)))
        for ra, cb in sorted(tests):
            p = assembly(a,b,ra,cb)
            q = classify(a,b,hist,ra,cb)
            assert p == q, (a,b,ra,cb,p,q)
            cases += 1
            slots += len(p)
    print("strip_checks", cases, "coefficients", slots,
          "enumerated_boards", boards, "distinct_signatures", unique)


def decoded_components(n, edges):
    adj = [[] for _ in range(n)]
    for a,b in edges:
        adj[a].append(b)
        adj[b].append(a)
    color = [-1]*n
    comps = 0
    for v in range(n):
        if color[v] >= 0:
            continue
        comps += 1
        color[v] = 0
        stack = [v]
        while stack:
            a = stack.pop()
            for b in adj[a]:
                if color[b] == -1:
                    color[b] = color[a] ^ 1
                    stack.append(b)
                elif color[b] == color[a]:
                    return 0
    return comps


def subsets_of(edges):
    for mask in range(1 << len(edges)):
        yield tuple(e for k,e in enumerate(edges) if (mask >> k) & 1)


def check_forgetting():
    total_uncolored = total_colorings = total_conn = 0
    for n in (2,4,6):
        all_edges = [(i,j) for i in range(n) for j in range(i+1,n)]
        ordered = Counter()
        balanced = set()
        for mask in range(1 << n):
            allowed = [(i,j) for i,j in all_edges if ((mask >> i) ^ (mask >> j)) & 1]
            for edges in subsets_of(allowed):
                ordered[edges] += 1
                if mask.bit_count()*2 == n:
                    balanced.add(edges)
        bip = {}
        connected = set()
        for edges in subsets_of(all_edges):
            comp = decoded_components(n, edges)
            if comp:
                bip[edges] = comp
                if comp == 1:
                    connected.add(edges)
                assert ordered[edges] == 2**comp
            else:
                assert not ordered[edges]
        assert set(ordered) == set(bip)
        for fugacity in (Fraction(1,3), Fraction(1), Fraction(2), Fraction(3)):
            mass = lambda graphs: sum((fugacity**len(g) for g in graphs), Fraction(0))
            uc = mass(bip)
            col = sum((m*fugacity**len(g) for g,m in ordered.items()), Fraction(0))
            cc = mass(connected)
            assert cc <= uc <= col/2
            assert sum(ordered[g]*fugacity**len(g) for g in connected) == 2*cc
            assert mass(balanced) <= uc
            # The separation applies separately within every fixed-edge slice.
            for k in range(n*n//4+1):
                assert all(ordered[g] == 2 for g in connected if len(g) == k)
        total_uncolored += len(bip)
        total_colorings += sum(ordered.values())
        total_conn += len(connected)
        print("forgetting_by_order", n, len(bip), len(connected), sum(ordered.values()),
              "balanced", len(balanced))
    print("forgetting_totals", total_uncolored, total_conn, total_colorings)


def conditioned_diagnostic(n, j, x=0.0):
    r = sqrt(2*log(2*n))
    center = r - (log(log(2*n))+log(4*pi))/(2*r)
    h = ceil(n/2 + sqrt(n)/2*(center+x/r))
    l = floor(n/2 - sqrt(n)/2*(center+x/r))
    a,b = n-j,n+j
    rr = ((h,b),)
    cc_hi = ((h,a),)
    cc_lo = ((0,l),)
    N = (a-1)*(b-1)
    m = a*b-N
    k = (a*b)//2
    coeffs = [0]*(m+1)
    coeffs[0] = comb(N,k)
    for s in range(m):
        coeffs[s+1] = coeffs[s]*(k-s)//(N-k+s+1)
    denom = comb(a*b,k)
    assert sum(v*w for v,w in zip(coeffs,ordinary_poly(m))) == denom
    out = []
    for cb in (cc_hi, cc_lo):
        expo = assembly(a,b,rr,cb,unexposed=False)
        joint = Fraction(sum(v*w for v,w in zip(coeffs,expo)),denom)
        canon = Fraction(sum(expo),1 << m)
        out.append(float(joint/canon))
    print("conditioned/canonical ratios", n, j, "high", h, "low", l,
          *(f"{v:.9f}" for v in out))


if __name__ == "__main__":
    check_strips()
    check_forgetting()
    for n,j in ((32,0),(64,1),(128,2),(256,3)):
        conditioned_diagnostic(n,j)
