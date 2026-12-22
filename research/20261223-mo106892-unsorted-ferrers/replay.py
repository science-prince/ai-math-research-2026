#!/usr/bin/env python3
"""Independent exact replay. Only finite fixtures; no extrapolation."""
from itertools import permutations, product
from functools import lru_cache

@lru_cache(None)
def universe(n):
    mask = (1 << n) - 1
    def is_ferrers(a):
        rows = [(a >> (i*n)) & mask for i in range(n)]
        return all((r & s) in (r, s) for r in rows for s in rows)
    return tuple(a for a in range(1 << (n*n)) if is_ferrers(a))

def signature(x, y):
    n = len(x)
    return sum((v < w) << (i*n+j) for i,v in enumerate(x) for j,w in enumerate(y))

def image(a, cut, n):
    mask = (1 << n) - 1
    out = 0
    while cut:
        b = cut & -cut
        i = b.bit_length() - 1
        out |= (a >> (n*i)) & mask
        cut ^= b
    return out

def mul(a, b, n):
    mask = (1 << n) - 1
    return sum(image(b, (a >> (n*i)) & mask, n) << (i*n) for i in range(n))

def get_tables(n):
    """Interval formula, and independent enumeration of total vertex orders."""
    F = universe(n)
    N = (1 << (n*n)) - 1
    formula = {
        (a,b):{c for c in F if c&lo == lo and c&hi == c}
        for a in F for b in F
        for lo,hi in [(mul(a,b,n), N ^ mul(N^a,N^b,n))]
    }
    observed = {(a,b):set() for a in F for b in F}
    best = {}
    count = 0
    for w in permutations(range(3*n)):
        x,y,z = w[:n],w[n:2*n],w[2*n:]
        a,b,c = signature(x,y),signature(y,z),signature(x,z)
        observed[a,b].add(c)
        colors = [0]*(3*n)
        for idx,r in enumerate(w):
            colors[r] = idx//n
        levels = 1 + sum(p<q for p,q in zip(colors,colors[1:]))
        best[a,b,c] = min(best.get((a,b,c), 3*n+1), levels)
        count += 1
    assert formula == observed
    assert len(best) == sum(map(len,formula.values()))
    assert max(best.values()) <= 2*n+1
    print("exact triples",n,len(F),len(best),count,"largest minimum-palette",max(best.values()))
    return formula, best

def numeric_table(n, levels):
    """No matrix-composition formula, just literal integer tuples."""
    vectors = list(product(range(levels), repeat=n))
    s = [[signature(x,y) for y in vectors] for x in vectors]
    diag = {s[i][i] for i in range(len(vectors))}
    triples = {(a,s[j][k],s[i][k]) for i,row in enumerate(s)
               for j,a in enumerate(row) for k in range(len(row))}
    return diag, triples

def valid_families(n, diag, triples):
    F = universe(n)
    d = set(diag)
    T = [(a,b,c) for a,b,c in triples]
    valid = []
    for m in range(1 << len(F)):
        A = frozenset(a for i,a in enumerate(F) if m>>i&1)
        if A&d:
            continue
        if all(a not in A or b not in A or c in A for a,b,c in T):
            valid.append(A)
    return valid

def winners(n):
    cuts = tuple(range(1 << n))
    for m in range(1 << len(cuts)):
        W = frozenset(u for i,u in enumerate(cuts) if m>>i&1)
        if W and 0 not in W and all(v in W for u in W for v in cuts if u&v==u):
            yield W

def selector_fixtures(n):
    F = universe(n)
    V = tuple(product(range(n+1),repeat=n))
    count = 0
    kernels=[]
    for W in winners(n):
        def selector(x):
            return max(min(v for i,v in enumerate(x) if U>>i&1) for U in W)
        scores = {v:selector(v) for v in V}
        family = frozenset(a for a in F if all(image(a,U,n) in W for U in W))
        kernels.append(family)
        for x,y in product(V,repeat=2):
            assert (signature(x,y) in family) == (scores[x] < scores[y])
            count += 1
    assert len(set(kernels)) == len(kernels)
    print("selector fixtures",n,len(kernels),count)
    return set(kernels)

def small_n(n, expected_best, kernels):
    last = None
    sizes = []
    for m in range(1,2*n+2):
        d,tr = numeric_table(n,m)
        assert tr == {k for k,v in expected_best.items() if v<=m}
        current = valid_families(n,d,tr)
        sizes.append(len(current))
        if m == 2*n:
            last = set(current)
    final = set(current)
    F = universe(n)
    positive = {A for A in final if all(b in A for a in A for b in F if a&b==a)}
    maximal = {A for A in final if not any(A<B for B in final)}
    assert maximal == kernels
    expected = [2,2,2] if n==1 else [8192,880,174,55,52]
    assert sizes == expected
    assert (len(positive),len(maximal)) == ((2,1) if n==1 else (26,4))
    removed = 0 if last is None else len(last-final)
    print("full rule census",n,sizes,len(positive),len(maximal),"last-level failures",removed)
    if n==2:
        excluded=11
        def match(a):
            return (a&9)==9 or (a&6)==6
        sharp = frozenset(a for a in F if match(a) and a!=excluded)
        assert sharp in last-final and removed==3

def sharp_family_up_to(m):
    # Labels of x and z are the identity; y exchanges the first two labels.
    for n in range(2,m+1):
        x = tuple(2*i for i in range(n))
        y = (3,1) + tuple(2*i+1 for i in range(2,n))
        z = tuple(2*i+2 for i in range(n))
        h = sum(1 << (i*n+j) for i in range(n) for j in range(i,n))
        a,b,c = signature(x,y),signature(y,z),signature(x,z)
        assert c==h and a!=h and b!=h
        ix = (1,0)+tuple(range(2,n))
        assert all(x[i]<y[ix[i]]<z[i] for i in range(n))
        assert all(z[i]<=x[i+1] for i in range(n-1))
        assert len(set(x+y+z))==2*n+1
    print("explicit sharpness witnesses",m-1)

def exotic(table):
    A,B=16,11
    assert signature((2,0,2),(0,1,0))==A
    assert signature((0,1,3),(2,1,0))==B
    assert all(not table[a,b] for a,b in product((A,B),repeat=2))
    assert mul(mul(A,B,3),A,3)==0
    assert all(not all(image(a,U,3) in W for a in (A,B) for U in W) for W in winners(3))
    print("unsorted n=3 non-domination example",A,B,"all four products incompatible")

if __name__ == "__main__":
    for n in range(1,4):
        t,m=get_tables(n)
        k=selector_fixtures(n)
        if n<=2:
            small_n(n,m,k)
        else:
            exotic(t)
    sharp_family_up_to(128)
    print("OK")
