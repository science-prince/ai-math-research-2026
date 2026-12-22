"""Independent finite checks for weighted release-word critical structure."""
from fractions import Fraction as F
from functools import reduce
from itertools import combinations, product
from math import gcd
from heapq import heappop, heappush
from random import Random
import hashlib


def graphs(n):
    edges = list(combinations(range(n), 2))
    for mask in range(1, 1 << len(edges)):
        nbh = [0]*n
        for j, (u, v) in enumerate(edges):
            if mask >> j & 1:
                nbh[u] |= 1 << v
                nbh[v] |= 1 << u
        yield tuple(nbh)


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


def stars(nbh):
    out, induced = set(), set()
    for center, ns in enumerate(nbh):
        L = ns
        while L:
            cloud = (1 << center) | L
            out.add(cloud)
            if all((nbh[v] & L) == 0 for v in bits(L)):
                induced.add(cloud)
            L = (L-1) & ns
    return sorted(out), sorted(induced)


def independent(nbh, mask):
    return all(not (nbh[v] & mask) for v in bits(mask))


def max_scores(nbh, weight, blocked, length):
    # Direct last-seen blocked-set automaton, no star decomposition.
    n = len(nbh)
    nexts = [[] for _ in range(1 << n)]
    for b in range(1 << n):
        if independent(nbh, b):
            nexts[b] = [(v, (b & ~nbh[v]) | (1 << v))
                        for v in range(n) if not (b >> v & 1)]
    state = {blocked: 0}
    out = [0]
    for _ in range(length):
        new = {}
        for b, value in state.items():
            for v, b1 in nexts[b]:
                val = value+weight[v]
                if b1 not in new or new[b1] < val:
                    new[b1] = val
        state = new
        assert state
        out.append(max(state.values()))
    return out


def thresholds(K, p, z):
    m = min(K)
    dist = {0: 0}
    queue = [(0, 0)]
    while queue:
        d, r = heappop(queue)
        if d != dist[r]:
            continue
        for k in K:
            rr, dd = (r+k) % m, d+k
            if rr not in dist or dd < dist[rr]:
                dist[rr] = dd
                heappush(queue, (dd, rr))
    out = {}
    for t in range(z+1):
        for r, d in dist.items():
            r1, q = (p+t+r) % m, p+t+d
            out[r1] = min(out.get(r1, q), q)
    return m, out


def sign_data(nbh, w):
    n = len(w)
    allstars, _ = stars(nbh)
    s = max(allstars, key=lambda m: F(sum(w[i] for i in bits(m)), m.bit_count()))
    lam = F(sum(w[i] for i in bits(s)), s.bit_count())
    shift = tuple(int(lam.denominator * (x-lam)) for x in w)
    P = {v for v in range(n) if shift[v] > 0}
    Z = {v for v in range(n) if shift[v] == 0}
    assert all(all(u not in P|Z for u in bits(nbh[v])) for v in P)
    d = {v: -shift[v]-sum(shift[u] for u in bits(nbh[v]) if u in P)
         for v in range(n) if v not in P}
    assert all(x >= 0 for x in d.values())
    T = {v for v, dv in d.items() if not dv and v not in Z}
    exact = {m.bit_count() for m in allstars if sum(shift[i] for i in bits(m)) == 0}
    literal_tight = []
    predicted = set()
    for v in T:
        positive = set(bits(nbh[v])) & P
        neutral = set(bits(nbh[v])) & Z
        assert positive
        predicted.update(range(1+len(positive), 2+len(positive)+len(neutral)))
        for k in range(len(neutral)+1):
            for zz in combinations(sorted(neutral), k):
                literal_tight.append((1 << v) | sum(1 << i for i in positive|set(zz)))
    zmax = max((len(set(bits(nbh[v])) & Z) for v in Z), default=0)
    predicted.update(range(2, zmax+2))
    for v in Z:
        neighbors = sorted(set(bits(nbh[v])) & Z)
        for k in range(1, len(neighbors)+1):
            for zz in combinations(neighbors, k):
                literal_tight.append((1 << v) | sum(1 << i for i in zz))
    assert exact == predicted
    assert set(literal_tight) == {m for m in allstars if sum(shift[i] for i in bits(m)) == 0}
    # Pointwise dual row decomposition, not merely optimal prefixes.
    return lam, shift, P, Z, d, exact, s.bit_count()


def verify_case(nbh, w, blocked, data, rng):
    n = len(w)
    lam, shift, P, Z, debt, K, s = data
    D = max(b.bit_count() for b in nbh)+1
    g = reduce(gcd, K)
    p = sum(not (blocked >> v & 1) for v in P)
    z = sum(not (blocked >> v & 1) for v in Z)
    S = sum(shift[v] for v in P if not (blocked >> v & 1))
    start = n-blocked.bit_count()+(s-1)*D
    m, A = thresholds(K, p, z)
    assert all(a <= p+z+(m//g-1)*D for a in A.values())
    onset = max(0, 1+max(a-m for a in A.values()))
    horizon = max(start+4*g+3, onset+2*m+2)
    scores = max_scores(nbh, shift, blocked, horizon)
    simple = [False] * (horizon+1)
    simple[0] = True
    for k in range(1, horizon+1):
        simple[k] = any(k >= j and simple[k-j] for j in K)
    for k, total in enumerate(scores):
        top = any(0 <= k-p-t and simple[k-p-t] for t in range(z+1))
        assert top == (k % m in A and k >= A[k % m])
        assert total <= S and (total == S) == top
        if k >= onset:
            assert top == (z >= g-1 or (k-p) % g <= z)
    if onset:
        k = onset-1
        assert scores[k] < S and (z >= g-1 or (k-p) % g <= z)
    least = next(d for d in range(1, g+1) if all(
        scores[k] == scores[k+d] for k in range(start, start+2*g)))
    assert least == (1 if z >= g-1 else g)
    # Generate an arbitrary word by checking the literal condition, independent
    # of the optimal-score DP. Start with the independent list B as a prefix.
    original = list(bits(blocked))
    word = original[:]
    c = [0]*n
    for _ in range(12):
        choices = []
        for v in range(n):
            before = next((j for j in range(len(word)-1,-1,-1) if word[j]==v), -1)
            if before < 0 or any(nbh[v] >> u & 1 for u in word[before+1:]):
                choices.append(v)
        assert choices
        v = rng.choice(choices)
        word.append(v)
        c[v] += 1
        misses = {u: 1-(blocked>>u&1)+sum(c[i] for i in bits(nbh[u]))-c[u] for u in P}
        assert all(x >= 0 for x in misses.values())
        Q = sum(shift[u]*d for u,d in misses.items())+sum(debt[u]*c[u] for u in debt)
        assert Q == S-sum(shift[u]*c[u] for u in range(n))
        assert (Q == 0) == (all(not d for d in misses.values()) and
                           all(not debt[u] or not c[u] for u in debt))
    return len(scores), 12, least


def solve(mat, vec):
    n = len(mat)
    a = [[*map(F,row), F(v)] for row,v in zip(mat,vec)]
    for j in range(n):
        pivot = next((i for i in range(j,n) if a[i][j]), None)
        if pivot is None:
            return None
        a[j], a[pivot] = a[pivot], a[j]
        v = a[j][j]
        a[j] = [x/v for x in a[j]]
        for i in range(n):
            if i != j and (v := a[i][j]):
                a[i] = [x-v*y for x,y in zip(a[i], a[j])]
    return tuple(row[-1] for row in a)


def frequency_vertices(nbh):
    n = len(nbh)
    # Independent exact vertex enumeration by every active-row basis.
    constraints = []
    for v in range(n):
        constraints.append([int(i == v) for i in range(n)])
        constraints.append([((nbh[v]>>i)&1)-int(i==v) for i in range(n)])
    got = set()
    for J in combinations(constraints,n-1):
        x = solve([[1]*n,*J],[1]+[0]*(n-1))
        if x is not None and all(sum(a*b for a,b in zip(R,x))>=0 for R in constraints):
            got.add(x)
    _, induced = stars(nbh)
    want = {tuple(F((m>>v)&1,m.bit_count()) for v in range(n)) for m in induced}
    assert got == want
    return len(got)


def schedule(nbh, rng):
    n = len(nbh)
    _, induced = stars(nbh)
    D = max(b.bit_count() for b in nbh)+1
    pieces = rng.sample(induced, rng.randint(1, min(n,len(induced))))
    mix = [rng.randrange(1,100) for _ in pieces]
    q = [F(a,sum(mix)*s.bit_count()) for a,s in zip(mix,pieces)]
    target = [sum(qi for s,qi in zip(pieces,q) if s>>v&1) for v in range(n)]
    assert sum(target) == 1
    B = rng.choice([b for b in range(1<<n) if independent(nbh,b)])
    blocked, t, c = B, 0, [0]*n
    counts = [0]*len(pieces)
    for _ in range(48):
        idx = min(range(len(pieces)), key=lambda i: (F(2*counts[i]+1,2)/q[i],i))
        event = F(2*counts[idx]+1,2)/q[idx]
        counts[idx] += 1
        assert all(abs(event*qi-ni)<=F(1,2) for qi,ni in zip(q,counts))
        members = list(bits(pieces[idx]))
        perms = [o for o in __import__('itertools').permutations(members)
                 if legal_order(nbh, blocked, o)]
        assert perms
        for v in perms[0]:
            assert not (blocked>>v&1)
            blocked = (blocked & ~nbh[v]) | (1 << v)
            c[v] += 1
            t += 1
            assert all(abs(cv-t*pv)<=F((len(pieces)+2)*D,4) for cv,pv in zip(c,target))
        assert all(abs(cv-t*pv)<=F(len(pieces)*D,4) for cv,pv in zip(c,target))
    return t


def legal_order(nbh, b, order):
    for v in order:
        if b >> v & 1:
            return False
        b = (b & ~nbh[v]) | (1 << v)
    return True


def examples(rng):
    # Same critical sizes and gcd 3; ready zero vertices alone cause collapse.
    nbh = (14,1,1,1,0,0)
    w = (0,3,5,7,4,4)
    data = sign_data(nbh,w)
    assert data[0] == 4 and data[5] == {3}
    out = []
    for B in (0,16,48):
        sc,_,least = verify_case(nbh,w,B,data,rng)
        shift, P, Z = data[1:4]
        p = sum(not (B >> v & 1) for v in P)
        z = sum(not (B >> v & 1) for v in Z)
        m,A = thresholds(data[5],p,z)
        out.append((z,least,m,tuple(sorted(A.items()))))
    assert [x[1] for x in out] == [1,3,3]
    return out


if __name__ == '__main__':
    rng = Random(138287)
    G=W=P=S=Q=V=R=0
    digest = hashlib.sha256()
    periods = {}
    for n in range(2,5):
        for nbh in graphs(n):
            G += 1
            V += frequency_vertices(nbh)
            for _ in range(10):
                R += schedule(nbh,rng)
            for w in product((-1,0,1), repeat=n):
                data = sign_data(nbh,w)
                W += 1
                for B in range(1<<n):
                    if not independent(nbh,B):
                        continue
                    s,q,p = verify_case(nbh,w,B,data,rng)
                    P += 1
                    S += s
                    Q += q
                    periods[p] = periods.get(p,0)+1
                    digest.update(repr((nbh,w,B,s,p)).encode())
    print('graphs',G,'weight fixtures',W,'independent prefix states',P,'length optima',S)
    print('literal deficit identities',Q,'exact active-basis vertices',V,'scheduled prefix positions',R)
    print('least-period counts',sorted(periods.items()),'test digest',digest.hexdigest())
    print('same star weights, isolated zero-ready examples',examples(rng))
