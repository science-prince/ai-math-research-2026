#!/usr/bin/env python3
"""Offline exact audit for the MO 138287 optimal-offset theorem."""
from collections import Counter
from fractions import Fraction
from functools import reduce
from hashlib import sha256
from itertools import combinations, product
from math import gcd
from random import Random


def legal_dp(adj, w, K):
    """Independent word algorithm: states are sets of blocked letters."""
    n = len(adj)
    masks = [sum(1 << j for j in row) for row in adj]
    states, result = {0: 0}, [0]
    for _ in range(K):
        nxt = {}
        for b, value in states.items():
            for i in range(n):
                if b >> i & 1:
                    continue
                z = (b & ~masks[i]) | (1 << i)
                q = value + w[i]
                if z not in nxt or nxt[z] < q:
                    nxt[z] = q
        states = nxt
        result.append(max(states.values()) if states else None)
    return result


def length_model(adj, w, K):
    """Star/core optimizer, independently of the operational word DP."""
    n = len(adj)
    alphas = []
    for u, row in enumerate(adj):
        # Enumerate the heaviest prefix at each possible leaf count.
        prefix = w[u]
        for d, q in enumerate(sorted((w[v] for v in row), reverse=True), 2):
            prefix += q
            alphas.append(Fraction(prefix, d))
    if not alphas:
        p = [0]
        for x in sorted(w, reverse=True):
            p.append(p[-1] + x)
        return 'edgeless', p + [None] * max(0, K+1-len(p)), [True] * (K+1), 0, 0
    alpha = max(alphas)
    p, q = alpha.numerator, alpha.denominator
    a = [q*x-p for x in w]
    S = [u for u in range(n) if a[u] > 0]
    T = [u for u in range(n) if a[u] <= 0]
    assert all(not set(adj[v]).intersection(S) for v in S)
    B = {u: tuple(v for v in adj[u] if a[v] > 0) for u in T}
    loss = {u: -a[u]-sum(a[v] for v in B[u]) for u in T}
    assert min(loss.values()) >= 0
    A = [u for u in T if B[u] and loss[u] == 0]
    Z = {u for u in T if a[u] == 0}
    s, C = len(S), sum(a[v] for v in S)

    def decode(k, ell):
        num = p*k+C-ell
        assert num % q == 0, (k,ell,num,q)
        return num // q

    if any(v in Z for u in Z for v in adj[u]):
        seen = [k >= s for k in range(K+1)]
        return 'neutral-edge', [decode(k,0) if yes else None for k,yes in enumerate(seen)], seen, 1, 0
    assert A
    mixes = [1+len(B[u]) for u in A if set(adj[u]) & Z]
    if mixes:
        m = min(mixes)
        # Guarantee exact saturation on length s + <m, m+1>.
        seen = [False]*(K+1)
        if s <= K:
            seen[s] = True
        for k in range(s,K+1):
            if seen[k]:
                for d in (m, m+1):
                    if k+d <= K:
                        seen[k+d] = True
        assert all(seen[k] for k in range(s+m*(m-1),K+1))
        return 'neutral-hub', [decode(k,0) if yes else None for k,yes in enumerate(seen)], seen, 1, 0

    D = min(sum(a[v] for v in B[u]) for u in A)
    H = max(2*D, 1+D*max((len(adj[z]) for z in Z), default=0))
    ds = sorted({1+len(B[u]) for u in A})
    g = reduce(gcd,ds)
    max_len = s + H * sum(1+len(B[u]) for u in T)
    m, M = ds[0]//g, ds[-1]//g
    conductor = (m-1)*M-m+1
    # Core enumeration only needs lengths at most K for finite predictions.
    # When the analytic eventual bound is in tested range no relevant cores
    # are dropped, so the residue minima can be checked directly as well.
    c, core_n = [0]*n, 0
    best = [None]*(K+1)
    best_r = [None]*g

    def save(pos, ell):
        nonlocal core_n
        if pos != len(S):
            v = S[pos]
            cap = 1 + sum(c[u] for u in adj[v])
            for slack in range(1+min(cap,(D-ell)//a[v])):
                c[v] = cap-slack
                save(pos+1, ell+a[v]*slack)
            return
        k = sum(c)
        if k > K or any(c[u] > 1+sum(c[v] for v in adj[u]) for u in T):
            return
        assert ell == C-sum(x*y for x,y in zip(a,c))
        core_n += 1
        if best[k] is None or ell < best[k]:
            best[k] = ell
        r = k % g
        if best_r[r] is None or ell < best_r[r]:
            best_r[r] = ell

    def tcounts(pos, par, L):
        if pos == len(T):
            save(0,par)
            return
        u = T[pos]
        cap = min(H,K-L)
        if loss[u]:
            cap = min(cap,(D-par)//loss[u])
        for x in range(cap+1):
            c[u] = x
            tcounts(pos+1,par+loss[u]*x,L+x)

    tcounts(0,0,0)
    for k in range(K+1):
        if best[k] is None:
            continue
        for d in ds:
            t = k+d
            if t <= K and (best[t] is None or best[k] < best[t]):
                best[t] = best[k]
    assert all(best[k] is not None for k in range(s,K+1))
    for k in range(max_len+g*conductor,K+1):
        assert best_r[k % g] == best[k]
        stats['explicit_tail_checks'] += 1
    seen = [k >= s for k in range(K+1)]
    return 'core', [decode(k,best[k]) if yes else None for k,yes in enumerate(seen)], seen, g, core_n


def graph(n, edges):
    adj = [[] for _ in range(n)]
    for u,v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj


digest, stats = sha256(), Counter()


def compare(adj,w,K):
    reach = legal_dp(adj,w,K)
    typ, pred, filter_, g, cores = length_model(adj,w,K)
    stats['instances'] += 1
    stats[f'{typ}_instances'] += 1
    stats['bounded_cores'] += cores
    stats['nontrivial_gcd'] += (g > 1)
    assert len(pred) >= len(reach)
    for k,(yes,a,b) in enumerate(zip(filter_, reach, pred)):
        if yes:
            assert a == b,(adj,w,K,typ,g,k,a,b)
            stats['compared_lengths'] += 1
    digest.update(repr((adj,tuple(w),typ,g,cores,tuple(reach))).encode()+b'\n')


def main():
    for n in range(1,5):
        edges = list(combinations(range(n),2))
        for mask in range(1<<len(edges)):
            adj = graph(n,[e for i,e in enumerate(edges) if mask >> i & 1])
            for w in product((-1,0,1),repeat=n):
                compare(adj,w,18)
    rng = Random(138287)
    for n,it in ((5,80),(6,12)):
        edges = list(combinations(range(n),2))
        for _ in range(it):
            adj = graph(n,[e for e in edges if rng.randrange(2)])
            compare(adj,[rng.randrange(-3,4) for _ in range(n)],16)
    # Realize every smallest eventual period 2..10 by an independent word DP.
    for r in range(1,10):
        adj = graph(r+1,[(0,v) for v in range(1,r+1)])
        reach = legal_dp(adj,[-r]+[1]*r,40)
        assert all(v == k % (r+1) for k,v in enumerate(reach))
        stats['sharp_period_graphs'] += 1
        stats['sharp_period_lengths'] += len(reach)
        digest.update(repr((r, tuple(reach))).encode()+b'\n')
    # Two truly different tight sizes (2 and 3), so gcd 1.
    compare(graph(4,[(0,2),(1,2),(1,3)]),[-1,-2,1,1],100)
    # Neither a neutral-only edge nor an accidental post-conductor check:
    # both length-3 and length-4 zero-loss blocks are available.
    compare(graph(4,[(0,1),(0,2),(0,3)]),[-2,1,1,0],100)
    # Period can strictly divide g: one free zero-score isolated vertex.
    compare(graph(3,[(0,1)]),[-1,1,0],40)
    assert legal_dp(graph(3,[(0,1)]),[-1,1,0],40) == [0]+[1]*40
    for k in sorted(stats):
        print(f'{k}={stats[k]}')
    print(f'case_transcript_sha256={digest.hexdigest()}')


if __name__ == '__main__':
    main()
