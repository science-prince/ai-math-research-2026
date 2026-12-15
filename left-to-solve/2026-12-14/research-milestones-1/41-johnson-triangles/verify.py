"""Standalone verifiers with no solver, third-party libraries or web access.

A. Verify the small affine certificates by testing the complete set of field
   ratios, not a sample. The accompanying proof explains the affine action.
B. Independently expand q=8,32 to all darts; check rotation data (where given).
C. Verify a supplied K8 rotation without any field assumptions at all.
"""
import sys
from itertools import combinations, permutations
from pathlib import Path

def orbit(d, transition):
    out, done = [], set()
    while d not in done:
        done.add(d); out.append(d); d = transition[d]
    assert d == out[0]
    return out

def circuit(C, start, size):
    z = orbit(start, C)
    assert len(z) == size
    return z

def check(q, expand=False):
    data = Path(f'd{q}.txt').read_text().splitlines()
    size, p = map(int, data[0].split())
    m = q - 1
    assert size == q and q >= 8 and (q & m) == 0 and q < p < 2*q
    # Iterating multiplication by T exhausts all nonzero residues modulo p.
    # Thus every nonzero residue is a unit, and T is a primitive element.
    F = []
    r = 1
    for j in range(m):
        F.append(r)
        r <<= 1
        if r >= q: r ^= p
    assert r == 1 and set(F) == set(range(1, q))
    G = {x:e for e,x in enumerate(F)}
    X = set(range(1, m))
    C = {i:G[1 ^ F[i]] for i in X}
    trip = [tuple(map(int, l.split())) for l in data[1:]]
    R, M = set(), {}
    for u,v,w in trip:
        assert (u+v+w) % m == 0
        for x,y in ((u,m-w),(v,m-u),(w,m-v)):
            assert x in X and y in X and x != y and x not in M and y not in M
            R.add(x)
            M[x] = y; M[y] = x
    assert set(M) == X and {m-x for x in R} == X - R
    assert {C[x] for x in R} == X - R
    assert all(C[C[x]] == x and M[M[x]] == x for x in X)
    J = {x:C[M[C[x]]] for x in X}
    # At vertex 01, the two star matchings M and J must form a single cycle.
    d, seen = 1, set()
    for k in range(q-2):
        assert d not in seen
        seen.add(d)
        d = (M if k%2 == 0 else J)[d]
    assert d == 1 and seen == X
    V = q*m//2; E = V*(q-2); H = 2*E//3
    assert H*3 == 2*E and (2-V+E-H) % 2 == 0
    g = (2-V+E-H)//2
    assert g*12 == (q+1)*(q-3)*(q-4) and q % 12 == 8
    print(f'q={q}, modulus {p}, {len(trip)} triples: exhaustive ratio test PASS; '
          f'link {q-2}, V={V} E={E} F={H} genus={g}')
    if not expand: return
    # Full expansion independent of the normalized star-matching computation.
    D = {}
    def put(a,b,c):
        for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
            assert (x,y) not in D
            D[x,y] = z
    def pair(i,j):
        return min(i,j), max(i,j)
    for i,j,k in combinations(range(q), 3):
        if (G[i^k]-G[i^j])%m in R: j,k=k,j
        put(pair(i,j),pair(i,k),pair(j,k))  # retained reverse of old mark
    for i in range(q):
        for u,v,w in trip:
            for d in range(m):
                put(*[pair(i, i^F[e%m]) for e in (d,d+u,d+u+v)])
    pairs = list(combinations(range(q), 2))
    assert len(D) == 2*E
    row = {}
    for x in pairs:
        neighbors = {pair(i,j) for i in x for j in range(q) if j not in x}
        rot = {y:D[y,x] for y in neighbors}
        row[x] = circuit(rot, min(neighbors), 2*(q-2))
        assert set(row[x]) == neighbors
    print(f'  fully expanded: {len(D)} directed edges each exactly once; '
          f'{len(row)} links all single cycles of length {2*(q-2)}')
    if q == 8: assert row == read_rotation()

def parse(s):
    a,b = map(int,s)
    assert 0 <= a < b < 8
    return (a,b)
def read_rotation():
    rows = {}
    for l in Path('rotation8.txt').read_text().splitlines():
        base, *targets = map(parse,l.split())
        assert base not in rows
        rows[base] = targets
    return rows
def check_rotation():
    pairs = set(combinations(range(8),2))
    D = {(a,b) for a,b in permutations(pairs,2) if len(set(a)&set(b)) == 1}
    rows = read_rotation()
    assert set(rows) == pairs
    face = {}
    for x,row in rows.items():
        assert len(row)==12 and set(row)=={y for y in pairs if (x,y) in D}
        for y,z in zip(row,row[1:]+row[:1]):
            face[y,x] = (x,z)
    assert D == set(face) == set(face.values()) and len(D)==336
    fs = set()
    while D:
        start = min(D)
        walk = circuit(face,start,3)
        assert set(walk) <= D
        D.difference_update(walk)
        fs.add(tuple(x for x,y in walk))
    assert len(pairs)==28 and len(fs)==112 and 28-168+112==2-2*15
    listed = [tuple(map(parse,l.split())) for l in Path('faces8.txt').read_text().splitlines()]
    assert len(listed) == len(fs) and set(listed)==fs
    print('rotation8.txt: independently checked with no field arithmetic: '
          '28 links of 12, 336 darts, 112 triangles, genus 15. Face list matches.')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Use plain Python without -O.')
    check_rotation()
    if '--rotation-only' not in sys.argv:
        for q in (8,32,128,512,2048,8192):
            check(q, expand=q<=32)
