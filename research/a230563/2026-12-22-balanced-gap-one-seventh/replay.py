#!/usr/bin/env python3
"""Independent exact certificate replay. Only the Python standard library is used."""
from itertools import product
from random import Random


class P:
    def __init__(self, dic):
        self.c = ({(0, 0): dic} if isinstance(dic, int) else dic).copy()
        self.c = {ij: val for ij, val in self.c.items() if val}

    @staticmethod
    def coerce(p):
        return p if isinstance(p, P) else P(p)

    def __add__(self, other):
        other = self.coerce(other)
        a = self.c.copy()
        for ij, k in other.c.items():
            a[ij] = a.get(ij, 0) + k
        return P(a)

    __radd__ = __add__

    def __neg__(self):
        return P({ij: -k for ij, k in self.c.items()})

    def __sub__(self, other):
        return self + -self.coerce(other)

    def __mul__(self, other):
        other = self.coerce(other)
        a = {}
        for (i, j), k in self.c.items():
            for (u, v), z in other.c.items():
                ij = (i + u, j + v)
                a[ij] = a.get(ij, 0) + k*z
        return P(a)

    __rmul__ = __mul__

    def __pow__(self, k):
        z = P(1)
        for _ in range(k):
            z *= self
        return z


def offsets(d, e):
    return (d+e+1, d+e+d*e-1, d+e+d*e)


def G(t, d, e):
    b, c, f = offsets(d, e)
    return t**7+(t+6*b)**7+(t+6*c)**7-(t+6*d)**7-(t+6*e)**7-(t+6*f)**7


def T(d, e):
    p, v = d*e, d+e
    return 15*p*p+15*p*v-7*p-14*v


def table(d, e):
    for k in range(3, 8):
        b, c, f = offsets(d, e)
        yield d**k+e**k+f**k-b**k-c**k


def all_sign_polynomials():
    x, y = P({(1,0):1}), P({(0,1):1})
    beta = list(table(x+1, y+2))
    cuts = [("bulk", x+5, y+5, 2), ("row1", 1, x+5, 3), ("row2", 2, x+2, 3),
            ("row3", 3, x+3, 3), ("row4", 4, x+5, 2)]
    out = []
    for key,d,e,j in cuts:
        mid = T(d,e)
        A, B = -G(mid-j,d,e), G(mid-j+1,d,e)
        out += [A,B]
        print(key, "monomials", len(A.c), len(B.c), "minimum coefficient", min(A.c.values()), min(B.c.values()))
    for a in beta + out:
        assert a.c[(0,0)] > 0 and min(a.c.values()) > 0
    print("coefficient-positive polynomials",len(beta)+len(out),
          "monomial total",sum(len(a.c) for a in beta+out))


SMALL = {(1,2):15, (1,3):39, (1,4):73, (4,4):922}


def cut(d,e):
    p=(d,e)
    if p in SMALL:
        a=6*SMALL[p]
        return a,a+6
    j=3 if d<=3 else 2
    l=T(d,e)-j
    return l,l+1


def verify_one(d,e):
    b,c,f=offsets(d,e)
    assert 0<d<=e<b<=c<f and b+c==d+e+f and f-c==1
    assert b*b+c*c-d*d-e*e-f*f==2
    assert all(q>0 for q in table(d,e))
    l,h=cut(d,e)
    assert 0<l<h and G(l,d,e)<0<G(h,d,e)
    assert all(z%6 for z in range(l+1,h))


if __name__=="__main__":
    all_sign_polynomials()
    grid=[(d,e) for d in range(1,151) for e in range(max(2,d),151)]
    for d,e in grid:
        verify_one(d,e)
    rng=Random(230563)
    for _ in range(6000):
        d, e = sorted((rng.randrange(1,10**6),rng.randrange(2,10**6)))
        verify_one(d,e)
    print("exact ordered grid d,e <= 150",len(grid))
    print("seeded wide ordered cases",6000)
    print("small exception cuts (d,e,i)",SMALL)
