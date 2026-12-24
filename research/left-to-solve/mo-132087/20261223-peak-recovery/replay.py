#!/usr/bin/env python3
"""Exact finite replay for the endpoint Hessian recovery paper.

Uses exact Fraction spline moment integrals, Gaussian elimination on the
actual free coordinates of each cube section, and tensor loops. This is
independent of the Lean proof terms; it does not prove an analytic limit.
"""
from fractions import Fraction as Q
from itertools import product
import random


def spline(e):
    """Rational C^2 profile with compact double primitive."""
    out = []
    for j, sign in enumerate((1, -1, -1, 1)):
        z = Q(j, 4)
        b = [z, z+e/4, z+(1-e)/4, z+Q(1, 4)]
        f = (0, sign, sign, 0)
        out.extend((b[i], b[i+1], Q(f[i]), Q(f[i+1])) for i in range(3))
    return out


def exact_spline_integrals(intervals):
    mean = moment = square = deficit = saturated = Q(0)
    primitive = slope = Q(0)
    for x, y, a, b in intervals:
        assert a*b >= 0 and -1 <= a <= 1 and -1 <= b <= 1
        l = y-x
        dz = l*(a+b)/2
        mt = l*l*(a+2*b)/6
        mean += dz
        moment += x*dz+mt
        square += l*(a*a+a*b+b*b)/3
        deficit += l*(1-abs(a)-abs(b)+(a*a+a*b+b*b)/3)
        saturated += l if abs(a) == abs(b) == 1 else Q(0)
        primitive += l*slope+l*l*(2*a+b)/6
        slope += dz
        # Each interval has no internal curvature sign switch. The bounds
        # from integrating |h|<=1 can be checked also at all rational joins.
        assert abs(primitive) <= 1 and abs(slope) <= 1
    assert primitive == slope == 0
    return mean, moment, square, deficit, saturated


def dot(a, b):
    return sum((x*y for x, y in zip(a,b,strict=True)), Q(0))


def solve_turn(A, free):
    """RREF obtains exact free-coordinate null vector, if there is one."""
    k = len(free)
    a = [[Q(row[j]) for j in free] for row in A]
    pivots = []
    i = 0
    for j in range(k):
        nonzero = next((t for t in range(i, len(a)) if a[t][j]), None)
        if nonzero is None:
            continue
        a[i], a[nonzero] = a[nonzero], a[i]
        p = a[i][j]
        a[i] = [x/p for x in a[i]]
        for t in range(len(a)):
            if t != i:
                u = a[t][j]
                a[t] = [x-u*y for x,y in zip(a[t], a[i], strict=True)]
        pivots.append(j)
        i += 1
    if len(pivots) == k:
        return None
    q = next(j for j in range(k) if j not in pivots)
    z = [Q(0)]*k
    z[q] = Q(1)
    for i, j in enumerate(pivots):
        z[j] = -a[i][q]
    return z


def round_cube(A, N):
    x = [Q(0)]*N
    reached = 0
    while True:
        free = [j for j in range(N) if abs(x[j]) < 1]
        v = solve_turn(A, free)
        if v is None:
            break
        dv = [Q(0)]*N
        for j, val in zip(free, v, strict=True):
            dv[j] = val
        assert any(dv) and all(dot(a, dv) == 0 for a in A)
        t = min((Q(1 if v > 0 else -1)-x[j])/v
                for j, v in enumerate(dv) if v)
        assert t > 0
        nxt = [a+t*b for a,b in zip(x,dv,strict=True)]
        assert all(abs(z)<=1 for z in nxt)
        assert sum(abs(z)<1 for z in nxt) < len(free)
        assert all(dot(a, nxt)==0 for a in A)
        x = nxt
        reached += 1
    return x, reached


def unit_direction(v):
    ss = dot(v, v)
    return [(1-ss)/(1+ss), *(2*x/(1+ss) for x in v)]


def main():
    profiles = intervals = 0
    for q in range(3, 25):
        for p in range(1, q//2+1):
            e = Q(p, q)
            if e >= Q(1,2):
                continue
            iv = spline(e)
            assert exact_spline_integrals(iv) == (
                0, 0, 1-4*e/3, 2*e/3, 1-2*e
            )
            assert len(iv) == 12
            intervals += len(iv)
            profiles += 1

    rng = random.Random(132087)
    solvers = rounds = loss_checks = 0
    largest_n = 0
    for r in range(8):
        for N in range(r+1, r+10):
            for mode in range(4):
                A = [[Q(rng.randrange(-4,5),rng.randrange(1,6))
                      for j in range(N)] for i in range(r)]
                if mode == 1 and len(A)>1:
                    A[-1] = [3*x for x in A[0]]
                if mode == 2:
                    A = [[Q(1 if i == j else 0) for j in range(N)] for i in range(r)]
                if mode == 3:
                    A = [[Q(0)]*N for _ in range(r)]
                x, turns = round_cube(A, N)
                bad = sum(abs(c)<1 for c in x)
                assert bad <= r and all(dot(a,x)==0 for a in A)
                if mode == 2:
                    assert bad == r  # sharp: forced-zero coordinates
                for w in ([Q(1,N)]*N,
                          [Q(rng.randrange(11),17*N) for _ in range(N)]):
                    E = sum(w)
                    kept = sum(wi*ci*ci for wi,ci in zip(w,x,strict=True))
                    lost = sum(wi*(1-ci*ci) for wi,ci in zip(w,x,strict=True))
                    assert 0 <= lost == E-kept <= bad*max(w) <= r*max(w)
                    loss_checks += 1
                solvers += 1
                rounds += turns
                largest_n = max(largest_n,N)

    units = entries = 0
    for d in range(1,7):
        for _ in range(20):
            theta = unit_direction([Q(rng.randrange(-6,7), rng.randrange(1,8))
                                    for i in range(d-1)])
            assert dot(theta,theta)==1
            trh = Q(rng.randrange(-10,11),7)
            H = {(i,j):trh*theta[i]*theta[j] for i,j in product(range(d), repeat=2)}
            T = {(i,j,k,l):H[i,j]*H[k,l]
                 for i,j,k,l in product(range(d), repeat=4)}
            assert sum(H[i,i] for i in range(d))==trh
            assert sum(v*v for v in H.values())==trh*trh
            assert sum(T[i,i,j,j] for i in range(d) for j in range(d))==trh*trh
            assert sum(T[i,j,i,j] for i in range(d) for j in range(d))==trh*trh
            entries += len(T)
            units += 1

    jensen = 0
    for s in range(1,20,2):
        for k in range(s+1):
            w = Q(k,s)
            for _ in range(35):
                a = Q(rng.randrange(-20,21), rng.randrange(1,10))
                b = Q(rng.randrange(-20,21), rng.randrange(1,10))
                g = w*a*a+(1-w)*b*b-(w*a+(1-w)*b)**2
                assert g >= 0 and g == w*(1-w)*(a-b)**2
                jensen += 1
    print(f"profiles={profiles} intervals={intervals} zero endpoint primitive/slope and exact energy")
    print(f"cube_sections={solvers} boundary_moves={rounds} heterogeneous/equal loss_checks={loss_checks} max_columns={largest_n}")
    print(f"rational_unit_directions={units} fourth_tensor_entries={entries} both trace contractions checked")
    print(f"weighted_two_cell_jensen={jensen}")
    print("PASS (exact rational arithmetic; no continuum, official check, or numeric tolerance claim)")


if __name__ == "__main__":
    main()
