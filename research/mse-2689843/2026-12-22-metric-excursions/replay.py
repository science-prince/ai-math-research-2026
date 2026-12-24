#!/usr/bin/env python3
"""Optional exact integer/Fraction checks, not a proof of the analytic limits."""
from fractions import Fraction as F
from math import isqrt

S = 1 << 112
D = 256

def h_interval(iv):
    l, u = iv
    L, U = l*l+4*S*S, u*u+4*S*S
    sl, su = isqrt(L), isqrt(U)
    su += (su*su < U)
    return (l+sl)//2, (u+su+1)//2

def g(y):
    return y - 1/y

def outside_signed(z, n):
    for j in range(n):
        if abs(z) < 1:
            return False
        if j+1<n:
            z = g(z)
    return True

def assert_inverse_interval(iv, nxt):
    l, u = map(lambda n:F(n,S), iv)
    L, U = map(lambda n:F(n,S), nxt)
    # A second, rational forward check of the inverse enclosure.
    assert 0 < L <= U and g(L) <= l <= u <= g(U)

def verify():
    # Independent interval generation from y=0, y=1 and 15 interior points.
    reference0, reference1 = (0,0), (S,S)
    grids = [(i*(S//16), i*(S//16)) for i in range(17)]
    qs = [reference1]
    checked, telescoped, derivative = 0, 0, 0
    for n in range(1,4097):
        next_grid = []
        for iv in grids:
            nxt = h_interval(iv)
            assert_inverse_interval(iv,nxt)
            l, u = nxt
            assert n*S*S <= l*l <= u*u <= (2*n+1)*S*S
            next_grid.append(nxt)
            checked += 1
        grids = next_grid
        # H_n(0) equals H_{n-1}(1). Its interval actually agrees.
        assert grids[0] == qs[-1]
        qs.append(grids[-1])
        l0,u0 = grids[0]
        l1,u1 = grids[-1]
        assert F(l1-u0,S) <= F(S,l1)
        assert F(u1-l0,S) >= F(S,u1)
        # Check the enclosing intervals overlap for H_n(1)-H_n(0)=1/q_n.
        assert max(F(l1-u0,S),F(S,u1)) <= min(F(u1-l0,S),F(S,l1))
        telescoped += 1

    powers=[F(1),F(4,3),F(2),F(16,7),F(3)]
    for y in powers:
        for d in map(F,range(-10,11)):
            dp=d*y*y/(1+y*y)
            assert d-dp==dp/(y*y)
            derivative += 1

    direct = 0
    for n in range(1,10):
        l,u = qs[n]
        aL,aU=F(S,u),F(S,l)
        for j in range(1,D):
            x=F(j,D)
            assert (x <= aL) or (x > aU)
            assert outside_signed(g(x),n) == (x<=aL)
            assert outside_signed(g(-x),n) == (x<=aL)
            direct += 2
    print("exact inverse/enclosure checks:",checked)
    print("exact endpoint/difference enclosure checks:",telescoped)
    print("exact derivative-weight arithmetic checks:",derivative)
    print("independent signed Fraction orbit/cut checks:",direct)

if __name__=="__main__":
    verify()
