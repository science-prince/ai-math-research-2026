"""Independent exact finite envelope checks. No real function is inferred from a fixture."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

L = Q(27, 50)
D = 1/L - 1
A = D/L - 1
assert D == Q(23, 27) and A == Q(421, 729)
assert (1+L)*Q(3, 8) <= A and (1+L)*Q(1, 2) <= D and Q(1, 2) <= A

rng = Random(134290)
def re():
    return Q(rng.randrange(-100, 101), rng.randrange(1, 31))

# Construct exact values of the equation with independent right-hand values;
# check the shifted affine cancellation by substitution into the original form.
for _ in range(8192):
    s = Q(rng.choice((-1, 1)))
    t, r1, r2, v1, v2 = [re() for _ in range(5)]
    a1 = t - ((t-s)/2 + r1)
    a2 = t - ((t-2*s)/2 + r2)
    r0 = (a1+a2)/2 + v1+v2 - t/2
    e = (2*r0-r1-r2)/4
    assert a1 == t/2+s/2-r1 and a2 == t/2+s-r2
    assert r0 == Q(3*s, 8)+(v1+v2)/2+e

# Enumerate all vertices of a bounded relaxation of the five-variable
# mixed-sign envelope instead of replaying its symbolic elimination.
# Variables: initial amplitudes a,b, one deficit e, new amplitudes p,q.
def add(coefficients, rhs, dest):
    dest.append(([Q(c) for c in coefficients], Q(rhs)))

bounds = []
for j, cap in enumerate((1, 1, 2*L-1, 1, 1)):
    row = tuple(int(i==j) for i in range(5))
    add(row, cap, bounds)
    add(tuple(-v for v in row), 0, bounds)
add((-1,-1,0,0,0), -1/L, bounds)
add((0,0,0,1,0), 3*L/2, bounds)
add((0,0,0,0,1), 3*L/2, bounds)
add((1,0,0,-1,0), L/2, bounds)
add((0,1,0,0,-1), L/2, bounds)
add((0,0,0,-1,0), -Q(1,2), bounds)

def solve(rows):
    mat = [coefs[:] + [val] for coefs,val in rows]
    for col in range(5):
        pivot = next((r for r in range(col,5) if mat[r][col]), None)
        if pivot is None:
            return None
        mat[col], mat[pivot] = mat[pivot], mat[col]
        row = mat[col]
        c = row[col]
        mat[col] = row = [v/c for v in row]
        for j in range(5):
            if j != col:
                c = mat[j][col]
                mat[j] = [x-c*y for x,y in zip(mat[j],row)]
    return tuple(row[-1] for row in mat)

vertices = set()
for selected in combinations(bounds, 5):
    vals = solve(selected)
    if vals is not None and all(sum(x*y for x,y in zip(coefs,vals)) <= limit
                                for coefs,limit in bounds):
        vertices.add(vals)
assert vertices
margin = min(-e+L*(a+b-p-q) for a,b,e,p,q in vertices)
assert margin == Q(113,2500)
same_sign_margin = min(2*d-L*(p+q-Q(3,4))-1
    for d,p,q in product((D,Q(1)), (Q(3,8),Q(1)), (Q(3,8),Q(1))))
assert same_sign_margin == Q(31,1080)

# Integer-free inverse-orbit check in normalized error units. The centered
# defect identity and both exponential envelopes are valid for arbitrary errors.
def inverse_orbit(n):
    tol = Q(rng.randrange(1,20), rng.randrange(1,20))
    x = re()
    q = tol + Q(rng.randrange(1,20), rng.randrange(1,20))
    beta, qstart = x - 2*q, q
    for k in range(1,n+1):
        eps = tol * Q(rng.randrange(-10,11),10)
        qnew = 2*q + eps
        xnew = x+qnew
        assert (xnew-2*qnew) - (x-2*q)==-eps
        assert abs(xnew-2*qnew-beta)<=k*tol
        assert tol+2**k*(qstart-tol)<=qnew<=2**k*(qstart+tol)-tol
        x,q = xnew,qnew
for _ in range(128):
    inverse_orbit(128)

# Shrinking-branch witnesses use exact fractions and no logarithms. They test
# the inequalities underlying the log-depth enclosure for many path choices.
a,b,T = Q(2,5), Q(3,5), Q(3,2)
for _ in range(1024):
    init = T+Q(rng.randrange(1,2**35), rng.randrange(1,10))
    y, n = init, 0
    while y>=T:
        parent = y
        y *= Q(rng.randrange(8,13),20)
        n += 1
    assert a*T<=y<T and T<=parent
    assert a**n*init<T<=b**(n-1)*init

print(f"affine exact fixtures=8192; sign-envelope vertices={len(vertices)}; "
      f"same-sign margin={same_sign_margin}; mixed-sign margin={margin}")
print("inverse-iteration updates=16384; shrink paths=1024; exact replay passed")
