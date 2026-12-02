"""Finite checks for the reversal audit. Standard library only, no file I/O."""
from collections import deque
from itertools import pairwise
from math import comb, factorial


def move(p, op):
    if op == 'L':
        return p[1:] + p[:1]
    if op == 'R':
        return p[-1:] + p[:-1]
    if op == 'X' and len(p) >= 2:
        return p[1:2] + p[:1] + p[2:]
    raise ValueError((op, len(p)))


def play(p, word):
    for op in word:
        p = move(p, op)
    return p


def sweep(j, mirror_inverse=False):
    """Return first edge, last edge, and visible-list word for one block."""
    lo, hi = 0, j - 1  # inclusive active positions
    edges = []
    while lo < hi:
        edges.extend(range(lo, hi))
        hi -= 1
        edges.extend(range(hi - 1, lo - 1, -1))
        lo += 1
    endpoints = (0, j // 2 - 1)
    if mirror_inverse:
        edges = [j - 2 - t for t in reversed(edges)]
        endpoints = ((j + 1) // 2 - 1, j - 2)
    assert (edges[0], edges[-1]) == endpoints and len(edges) == comb(j, 2)
    cards = list(range(j))
    for t in edges:
        cards[t], cards[t + 1] = cards[t + 1], cards[t]
    assert cards == list(reversed(range(j)))

    word = ['X']
    for t, nxt in pairwise(edges):
        assert abs(nxt - t) == 1
        word.extend(('L' if nxt > t else 'R', 'X'))
    return edges[0], edges[-1], ''.join(word)


def witness(n):
    return bytes([1, 0]) + bytes(range(n - 1, 1, -1))


def check_words():
    for n in range(4, 129):
        e = bytes(range(n))
        s, k = e[::-1], n // 2
        for a in range(k, n - k + 1):  # both balanced orders when n is odd
            b = n - a
            u, end_a, word_a = sweep(a, mirror_inverse=True)
            start_b, end_b, word_b = sweep(b)
            assert a + start_b - end_a == 2
            core = word_a + 'LL' + word_b
            swaps = comb(a, 2) + comb(b, 2)
            assert core.count('X') == swaps and len(core) == 2 * swaps
            phase = (a + end_b) - (a - u)
            extra = int(n % 2 == 1 and a % 2 == 1)
            assert phase == k - 2 + extra
            actual = play(e, core)
            assert actual == s[phase:] + s[:phase], (n, a, 'core')
            tail = 'R' * phase
            assert len(core + tail) == comb(n, 2) - 2 + extra
            final = play(actual, tail)
            assert final == s and play(final, 'RR') == witness(n), (n, a, 'final')
    print('n=4..128: block words, lengths, core/final endpoints and RR witness passed.')


def printed_formula(n, i):
    k, h = n // 2, (n + 1) // 2
    x = k - 2 - n + i
    return k * (k - 1) + h * (h - 1) + min(abs(x), abs(n - x))


def check_examples():
    target4 = play(b'1234', 'XLLXR')
    assert printed_formula(4, 1) == 7 and target4 == b'1432'
    assert move(target4, 'R') == b'2143'
    trace = [b'12345']
    word = 'XRXLXLLX'
    for op in word:
        trace.append(move(trace[-1], op))
    assert len(word) == 8 and printed_formula(5, 4) == 9
    assert trace == b'12345 21345 52134 25134 51342 15342 53421 34215 43215'.split()
    assert move(trace[-1], 'L') == b'32154' and play(trace[-1], 'LL') == b'21543'
    print('n=4 i=1: printed 7, XLLXR -> 1432. n=5 i=4: printed 9,', word)
    print(' -> '.join(p.decode('ascii') for p in trace))


def check_bfs(n):
    e = bytes(range(n))
    dist, queue = {e: 0}, deque([e])
    letters = 'XLR' if n >= 2 else 'LR'
    while queue:
        p = queue.popleft()
        for op in letters:
            q = move(p, op)
            if q not in dist:
                dist[q] = dist[p] + 1
                queue.append(q)
    assert len(dist) == factorial(n)
    s, diameter = e[::-1], max(dist.values())
    if n >= 4:
        N = comb(n, 2)
        assert (dist[s], dist[witness(n)], diameter) == (N - 2, N, N)
        for t in range(n):  # also check the repaired expression for the shifted targets
            r = (t + 2) % n
            assert dist[s[t:] + s[:t]] == N - min(r, n - r), (n, t)
    else:
        assert dist[s] == diameter == n - 1
    print(n, len(dist), dist[s], dist[witness(n)] if n >= 4 else '-', diameter, sep='\t')


def check_ten():
    e = bytes(range(10))
    fronts = [{e}, {e[::-1]}]
    seen = [side.copy() for side in fronts]
    depth = 0  # the two disjoint BFS balls have radii summing to depth
    while True:
        side = depth % 2
        fresh = {move(p, op) for p in fronts[side] for op in 'XLR'} - seen[side]
        depth += 1
        if not fresh.isdisjoint(seen[1 - side]):
            assert depth == 43
            print('n=10, bidirectional BFS: reversal =', depth)
            return
        assert fresh
        seen[side].update(fresh)
        fronts[side] = fresh

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable the checks.')
    check_words()
    check_examples()
    print('n\tstates\treversal\twitness\tdiameter')
    for size in range(1, 10):
        check_bfs(size)
    check_ten()
