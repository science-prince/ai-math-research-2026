"""Exact finite replay. Standard-library integer arithmetic, no proof oracle."""
from math import isqrt
from itertools import product

DIGITS = {2: (1, 0), 5: (0, 1), 8: (3, 0)}
FAMILIES = (
    (2, 5, 2, 1), (2, 175, 4, 2), (5, 25, 3, 1),
    (5, 875, 5, 2), (8, 10, 2, 1), (8, 35, 2, 2),
)

def square(n):
    return n >= 0 and isqrt(n)**2 == n

def v5(n):
    k = 0
    while n % 5 == 0:
        n //= 5
        k += 1
    return k

def factors(d, L):
    """Complementary positive factors in the known 2,5-smooth product."""
    u, v = DIGITS[d]
    u += L - 2
    v += L
    D = (d * 10**L)//4
    for j in range(v+1):
        for i in range(u+1):
            a = 5**j << i
            b = D//a
            if a < b:
                yield a, b

def test_catalogue(M):
    pairs = doubled = 0
    for d, (alpha, beta) in DIGITS.items():
        offsets = {}
        for L in range(2, M+1):
            count = 0
            rep = d*((10**L-1)//9)
            for a,b in factors(d,L):
                gap = b-a
                c, rem = divmod(gap*gap+d, 9)
                assert rem == 0 and (a+b)%3 == 0
                assert square(rep+c) and isqrt(rep+c)==(a+b)//3
                w = v5(gap)
                assert w == min(v5(a),v5(b))
                # The two valid cutoff inequalities, using the unnormalized integers.
                assert 5**(L+beta-w) <= 2*gap or 5**(L+beta-2*w) <= 2**(L+alpha-1)
                if c not in offsets:
                    offsets[c] = [L]
                else:
                    assert offsets[c][-1] < L
                    offsets[c].append(L)
                    assert len(offsets[c]) == 2
                count += 1
            assert count == (L+alpha-1)*(L+beta+1)//2
            pairs += count
        found = {c: tuple(ll) for c,ll in offsets.items() if len(ll) == 2}
        expected = {}
        for d2,r0,L0,h in FAMILIES:
            if d2 != d:
                continue
            while L0+h <= M:
                assert (r0*r0+d)%9 == 0
                c = (r0*r0+d)//9
                expected[c] = (L0,L0+h)
                r0 *= 10
                L0 += 2
        assert found == expected
        doubled += len(found)
    return pairs,doubled

def test_small_direct(cmax, M):
    queries = hits = 0
    for d in range(1,9):
        eligible = [c for c in range(1,cmax+1) if square(9*c-d)]
        for L in range(2, M+1):
            D = d*((10**L-1)//9)
            direct = {c for c in eligible if square(D+c)}
            factored = set()
            if d in DIGITS:
                for a,b in factors(d,L):
                    c = ((b-a)**2+d)//9
                    if c <= cmax:
                        factored.add(c)
            assert direct == factored
            queries += len(eligible)
            hits += len(direct)
    return queries,hits

def test_normalized(N):
    comparisons = found = 0
    for u,v,h in product(range(1,N+1),range(N+1),range(1,N+1)):
        if (u-v)%2 == 0:
            continue
        x,y=2**u,5**v
        xx,yy=2**(u+h),5**(v+h)
        inter = {x*y-1, abs(y-x)} & {xx*yy-1, abs(yy-xx)}
        expected = {(1,0,1):{1}, (3,0,2):{7}}.get((u,v,h),set())
        assert inter == expected
        found += len(inter)
        comparisons += 1
    return comparisons,found

if __name__ == "__main__":
    a,b = test_catalogue(96)
    c,d = test_small_direct(100_000,35)
    e,f = test_normalized(64)
    print("complete complementary divisor catalogue, L=2..96:",a,"offset-length pairs;",b,"double-hit offsets")
    print("direct isqrt cross-check, c<=100000 and L=2..35:",c,"queries;",d,"hits")
    print("normalized aligned/split power-gap comparison, u,v,h<=64:",e,"comparisons;",f,"collisions")
    print("all counts finite; the all-length classification uses the paper bridge and Lean arithmetic core")
