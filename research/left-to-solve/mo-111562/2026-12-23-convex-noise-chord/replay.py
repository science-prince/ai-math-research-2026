#!/usr/bin/env python3
"""Independent exact tests for finite minimax, the path and the square tube."""
from fractions import Fraction as F
from itertools import product
from random import Random

def finite_fibers():
    grid = list(product(range(-1, 2), repeat=2))
    ps = range(-3, 4)
    n = nobs = 0
    for mask in range(1, 2**len(grid)):
        k = [w for i, w in enumerate(grid) if mask >> i & 1]
        # Difference representation is computed independent of observed fibers.
        diffs = {(w[0]-z[0], w[1]-z[1]) for w in k for z in k}
        for j in product(range(-2, 3), repeat=2):
            if j == (0, 0):
                continue
            alpha = F(2 if n % 2 else -3, 7)
            obs = {}
            for theta, w in product(ps, k):
                y = (j[0]*theta+w[0], j[1]*theta+w[1])
                obs.setdefault(y, []).append(alpha*theta)
            # Explicit endpoints and worst error of the midpoint estimator.
            actual = 0
            for values in obs.values():
                est = (min(values)+max(values))/2
                actual = max(actual, *(abs(est-x) for x in values))
            predicted = max(abs(alpha*d)/2 for d in range(-6, 7)
                            if (j[0]*d, j[1]*d) in diffs)
            assert actual == predicted
            nobs += len(obs)
            n += 1
    return n, nobs

def path_cases():
    rng = Random(111562)
    def rat(a, b):
        return F(rng.randint(a, b), rng.randint(1, 15))
    checks = nodes = 0
    for k in range(1024):
        n = k % 37
        w = [F(0)] + [rat(1, 25) for _ in range(n)] + [F(0)]
        x = [rat(-7, 7) for _ in w]
        u = [a*b for a, b in zip(w, x)]
        lam = min(((2*w[i]-w[i-1]-w[i+1])/w[i] for i in range(1,n+1)), default=F(0))
        # Direct quadratic form from the diagonal and the two off diagonals.
        d = 2*sum(v*v for v in u[1:-1])-2*sum(a*b for a,b in zip(u,u[1:]))
        mass = sum(v*v for v in u[1:-1])
        assert d == sum((a-b)**2 for a,b in zip(u,u[1:]))
        assert d >= lam * mass
        # Squaring separately gives a divisional form of the ground transform.
        v = sum(w[i]*w[i+1]*(u[i]/w[i]-u[i+1]/w[i+1])**2
                for i in range(1,n))
        pot = sum(((2*w[i]-w[i-1]-w[i+1])/w[i]-lam)*u[i]**2 for i in range(1,n+1))
        assert d == lam * mass + v + pot
        # Direct exact integration of a + t(b-a) over each normalized element.
        mass_integral = sum(a*a+a*(b-a)+(b-a)**2/3 for a,b in zip(u,u[1:]))
        assert 6*mass_integral == 6*mass-d
        checks += 1
        nodes += n
    # An independent two-point Rayleigh check, including the equality set.
    for x, y in product(range(-11, 12), repeat=2):
        ene = x*x+(x-y)**2+y*y
        assert ene >= x*x+y*y
        assert (ene == x*x+y*y) == (x == y)
    return checks, nodes, 23**2

def square_tube():
    n = 0
    for denom in range(2, 71):
        for num in range(1,denom):
            a = F(num,denom)
            b = 1-a
            for s,t in product((-a,a),(-b,b)):
                assert -1 <= s+t <= 1 and -1 <= s-t <= 1
            # Compute I_X/pi^2 by differentiating the inverse linear transform,
            # then invert its matrix using the determinant.
            diag = (1/a**2+1/b**2)/4
            off = (1/a**2-1/b**2)/4
            det = diag**2-off**2
            icr = ((diag/det,-off/det),(-off/det,diag/det))
            got = sum(sum(row) for row in icr)
            assert got == 4*a*a < 4
            assert icr[0][0] == a*a + b*b and icr[0][1] == a*a - b*b
            n += 1
    assert 4*F(69,70)**2 > F(98,100)*F(98,100)*4
    return n

if __name__ == "__main__":
    a,b = finite_fibers()
    p,q,z = path_cases()
    t = square_tube()
    print(f"exact finite bounded-noise minimax: {a} models, {b} observation fibers")
    print(f"exact path transforms: {p} rational cases with {q} total interior knots; {z} two-site fixtures")
    print(f"exact correlated-square checks: {t} rational tube half-widths")
    print("pass; all replay arithmetic is exact; no continuous theorem asserted from testing")
