"""Independent exact sparse-polynomial determinant, jet and bracket replay."""
from fractions import Fraction as Q
from itertools import permutations, product

ZERO, ONE = {}, {0: Q(1)}


def const(x):
    return {0: Q(x)} if x else {}


def add(a, b):
    c = a.copy()
    for i, y in b.items():
        c[i] = c.get(i, 0) + y
        if c[i] == 0:
            del c[i]
    return c


def scale(a, c, pad=0):
    return {i + pad: c * y for i, y in a.items()} if c else {}


def mul(a, b):
    out = {}
    for i, x in a.items():
        out = add(out, scale(b, x, i))
    return out


def determinant33(entries):
    terms = {}
    for p in permutations(range(3)):
        inv = sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
        monomial = ONE
        for i, j in enumerate(p):
            monomial = mul(monomial, entries[i][j])
        terms = add(terms, scale(monomial, (-1)**inv))
    return terms


def char_from_permutations(a, b, q):
    # Encode z^i v^j by exponent i+8j; i<8 throughout this calculation.
    # Move each squared weight times v to the upper edge and -1 below:
    # the two transpositions give exactly the same determinant.
    z = {1: Q(1)}
    d = a+b
    mat = ((z, {8: -2*a*q}, ZERO),
           (const(-1), add(z, const(-a)), {8: -b*q}),
           (ZERO, const(-1), add(z, const(-d))))
    return determinant33(mat)


def at_z(coeffs, z):
    maxima = max(i % 8 for i in coeffs)
    powers = [ONE]
    for _ in range(maxima):
        powers.append(mul(powers[-1], z))
    out = {}
    for ij, c in coeffs.items():
        j, i = divmod(ij, 8)
        out = add(out, scale(powers[i], c, j))
    return out


def evaluate(poly, x):
    return sum(c*x**i for i, c in poly.items())


def root_jet(coeffs, a, order=4):
    z = const(a)
    p0_derivative = sum(i*c*a**(i-1) for i, c in coeffs.items() if 0<i<8)
    assert p0_derivative
    for j in range(1, order+1):
        discrepancy = at_z(coeffs, z).get(j, 0)
        z = add(z, {j: -discrepancy/p0_derivative} if discrepancy else ZERO)
    assert not any(j <= order for j in at_z(coeffs, z))
    return z


families = branches = 0
for i, j, h in product(range(1, 9), range(1, 10), range(1, 8)):
    a, b, q = Q(i, 4), Q(j, 5), Q(h, 6)
    p = char_from_permutations(a, b, q)
    jets = [root_jet(p, r) for r in (Q(0), a, a+b)]
    quad = tuple(z[1] for z in jets)
    quart = tuple(z.get(2, 0) for z in jets)
    target = (2*q*q*(2*a+b)/(a*(a+b)),
              -q*q*(a+2*b)/(a*b),
              q*q*(a-b)/(b*(a+b)))
    c = 2*q*q*(a*a+a*b+b*b)/(a*b*(a+b))
    assert quad == (-2*q, q, q) and quart == target
    assert quart[1] - quart[2] == -c and c > 0
    assert all(sum(z.get(k, 0) for z in jets) == 0 for k in range(1, 5))
    families += 1
    branches += 3

p = char_from_permutations(Q(1), Q(2), Q(1, 2))
jets = [root_jet(p, Q(a)) for a in (0, 1, 3)]
assert [z.get(2, 0) for z in jets] == [Q(2, 3), Q(-5, 8), Q(-1, 24)]
assert jets[2].get(3, 0) == 0
assert jets[2][4] == Q(13, 3456)
brackets = 0
for i in range(1, 513):
    v = Q(i, 51200)
    for j, (a, z) in enumerate(zip((0, 1, 3), jets)):
        pred = sum(z.get(k, 0)*v**k for k in range(3))
        rad = 4*v**3 if j < 2 else v**4/40
        lo, hi = pred-rad, pred+rad
        assert a - Q(1, 4) < lo < hi < a + Q(1, 4)
        vals = [evaluate(at_z(p, const(e)), v) for e in (lo, hi)]
        sign = (1, -1, 1)[j]
        assert sign*vals[0] < 0 < sign*vals[1]
        brackets += 1

characters = 0
for i, j, k in product(range(-10, 11), repeat=3):
    b = -24*i+12*j+12*k
    g = 16*i-15*j-k
    if b == 0:
        assert k == 2*i-j and g == -14*(j-i)
    assert (b == g == 0) == (i == j == k)
    characters += 1

print(f"{families} positive rational families; {branches} exact root jets through order 4 in v")
print(f"{brackets} exact nominal root brackets with sign changes")
print(f"{characters} integer characters; no additional zero directions")
print("Nominal upper root: v^3 coefficient 0, v^4 coefficient 13/3456")
print("EXACT_REPLAY_OK")
