#!/usr/bin/env python3
"""Rebuild and verify the finite exact graph for MSE 3779447.

No dependencies beyond Python 3. Optional --tsv writes the sorted exact rank table.
This is not a Lean proof; the graph lemma and the arithmetic replay have separate scope.
"""
import argparse
from collections import deque
from hashlib import sha256
from math import prod
from pathlib import Path

LIMIT = 50_000
EXPECTED = "923c2a45c3c1ef8b76a1bdb26b6c1560e52b365f0a413fa0e4745790c522dc1c"


def primes_through(limit):
    primes = [2]
    for candidate in range(3, limit + 1, 2):
        for divisor in primes:
            if divisor * divisor > candidate:
                primes.append(candidate)
                break
            if candidate % divisor == 0:
                break
    return primes


def factor_prefix(n, primes):
    """Extract every prime factor at most LIMIT; represent any residual separately."""
    original = n
    factors = []
    product = 1
    for q in primes:
        if q * q > n:
            if n > 1 and n <= LIMIT:
                factors.append((n, 1))
                product *= n
                n = 1
            break
        e = 0
        while n % q == 0:
            n //= q
            e += 1
        if e:
            factors.append((q, e))
            product *= pow(q, e)
    assert product * n == original
    return factors, n


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tsv", type=Path, help="write source, rank, sigma, and targets")
    args = ap.parse_args()

    primes = primes_through(LIMIT)
    vertices = primes[1:]
    pred = {p: [] for p in vertices}
    edges, sums = {}, {}
    checks = 0

    for p in vertices:
        C = p * p + p + 1
        factors, residual = factor_prefix(C, primes)
        # sqrt(C) < p+1 <= LIMIT; anything left is one last prime.
        if residual > 1:
            assert residual > LIMIT
            assert residual == C // prod(q ** e for q, e in factors)
            factors.append((residual, 1))
        assert C == prod(q ** e for q, e in factors)
        value = prod((q ** (e + 1) - 1) // (q - 1)
                                       for q, e in factors)
        sums[p] = value

        from_factor, _ = factor_prefix(value, primes)
        adj = tuple(q for q in vertices if value % q == 0)
        assert adj == tuple(q for q, _ in from_factor if q != 2)
        checks += len(vertices)
        edges[p] = adj
        for q in adj:
            pred[q].append(p)

    outdegree = {p: len(edges[p]) for p in vertices}
    rank = {p: 0 for p in vertices}
    queue = deque(p for p in vertices if outdegree[p] == 0)
    sinks = len(queue)
    processed = 0
    while queue:
        v = queue.popleft()
        processed += 1
        for u in pred[v]:
            rank[u] = max(rank[u], rank[v] + 1)
            outdegree[u] -= 1
            if outdegree[u] == 0:
                queue.append(u)
    assert processed == len(vertices)
    assert all(rank[p] > rank[q] for p in vertices for q in edges[p])

    data = "".join(f"{p}\t{rank[p]}\t{sums[p]}\t{','.join(map(str, edges[p]))}\n"
                   for p in vertices).encode("ascii")
    digest = sha256(data).hexdigest()
    count = sum(map(len, edges.values()))
    sources = sum(not pred[p] for p in vertices)
    assert (len(vertices), count, checks, sinks, sources, max(rank.values())) == (
        5132, 14677, 26337424, 271, 3775, 20)
    assert len(data) == 139414 and digest == EXPECTED
    if args.tsv:
        args.tsv.write_bytes(data)
    print(f"vertices={len(vertices)} edges={count} exact_divisibility_tests={checks}")
    print(f"ranked={processed} sinks={sinks} sources={sources} max_rank={max(rank.values())}")
    print(f"bytes={len(data)} sha256={digest}")
    print("PASS: complete induced graph; every edge is strictly downward")


if __name__ == "__main__":
    main()
