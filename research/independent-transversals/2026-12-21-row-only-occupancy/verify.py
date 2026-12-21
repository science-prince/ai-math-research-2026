"""Exact finite checks of the multiplicity identity and R72b row-only fixture.

This is plain Python, with no numerical or optimization libraries. Finite
tests are not the proofs of the large-n theorem in PROOF.md.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod
from random import Random


def labelled_choices(left, right):
    return [[(j, b, label) for j, (ell, rr) in enumerate(zip(L, R))
             for b, lim in ((0, ell), (1, rr)) for label in range(lim)]
            for L, R in zip(left, right)]


def partial(T):
    p = {}
    for j, b, _ in T:
        if j in p and p[j] != b:
            return None
        p[j] = b
    return p


def literal_recount(left, right):
    n, k = len(left), len(left[0])
    options = labelled_choices(left, right)
    clean = 0
    weighted = {}
    occupied = {}
    orders = {}
    for T in product(*options):
        p = partial(T)
        if p is None:
            continue
        clean += 1
        for bits in product((0, 1), repeat=k-len(p)):
            it = iter(bits)
            cut = tuple(p[j] if j in p else next(it) for j in range(k))
            weighted[cut] = weighted.get(cut, 0) + (1 << len(p))
            orders[cut] = orders.get(cut, 0) + 1
            occ = occupied.setdefault(cut, [0] * k)
            for j in p:
                occ[j] += 1
    assert sum(weighted.values()) == (1 << k) * clean
    for s in product((0, 1), repeat=k):
        selected = [[(left if b == 0 else right)[i][j]
                     for j, b in enumerate(s)] for i in range(n)]
        z = [sum(row) for row in selected]
        c = prod(z)
        assert orders.get(s, 0) == c
        if not c:
            continue
        for j in range(k):
            num = c - prod(v-row[j] for v, row in zip(z, selected))
            assert occupied[s][j] == num
            lam = sum(Q(row[j], v) for row, v in zip(selected, z))
            if lam <= Q(3, 2):
                assert Q(num, c) >= lam/2
        assert discrete_support_lower_bound(orders[s], sum(occupied[s]), weighted[s])
    return clean, len(orders)


def discrete_support_lower_bound(c, total_support, weighted):
    q = total_support // c
    return weighted >= c * (1 << q)


def arbitrary_layout(n, d, rng):
    k = n+2
    cap = [d] * (2*n) + [0] * (2*(k-n))
    for _ in range(7*n):
        a,b = rng.randrange(len(cap)),rng.randrange(len(cap))
        if a != b and cap[a] and cap[b] < d:
            cap[a] -= 1
            cap[b] += 1
    deck = [a for a,m in enumerate(cap) for _ in range(m)]
    rng.shuffle(deck)
    L, R = [[0]*k for _ in range(n)], [[0]*k for _ in range(n)]
    for i in range(n):
        for a in deck[2*d*i:2*d*(i+1)]:
            (R if a & 1 else L)[i][a//2] += 1
    return L, R


def row_only(n, d, h=16):
    assert n % h == 0 and d % h == 0 and h % 2 == 0
    e = d // h
    L, R = [[0]*n for _ in range(n)], [[0]*n for _ in range(n)]
    for i in range(n):
        start, r = h*(i//h), i%h
        for j in range(start+1,start+h):
            L[i][j] = R[i][j] = e
        (L if r < h//2 else R)[i][start] = 2*e
    return L, R


def block_formula(h, d):
    e = d // h
    S = [[1]+[0]*h]
    for a in range(1,h+1):
        S.append([0]+[S[-1][b-1]+b*S[-1][b] for b in range(1,h+1)])
    injections, a = [1], 1
    for j in range(1,h):
        a *= h-j
        injections.append(a)
    def regular(t):
        return e**t * sum(S[t][k]*injections[k]*(1 << k)
                          for k in range(min(h-1,t)+1))
    return regular(h) + 2*sum(comb(h//2,j)*(2*e)**j*regular(h-j)
                               for j in range(1,h//2+1))


if __name__ == "__main__":
    rng = Random(2891537)
    cnt=active=0
    for n in range(1,6):
        for d in range(1,4):
            for _ in range(3):
                a,b = literal_recount(*arbitrary_layout(n,d,rng))
                assert a > 0
                cnt += 1
                active += b
    print("general labelled exact layouts",cnt,"productive orientation tables",active)

    for h in (2,4):
        a,_=literal_recount(*row_only(h,h,h))
        assert a==block_formula(h,h)
        print("one block literal vs Stirling",h,a)
    n,d,h=256,128,16
    L,R=row_only(n,d,h)
    D=[[a-b for a,b in zip(l,r)] for l,r in zip(L,R)]
    assert all(sum(l)+sum(r)==2*d for l,r in zip(L,R))
    assert all(sum(row[j] for row in M)==d for M in (L,R) for j in range(n))
    Emax=max(sum(v*v for v in z) for z in D)
    Cmax=max(sum(row[j]**2 for row in D) for j in range(n))
    assert Q(Emax,d*d)==Q(1,64)==Q(n.bit_length()-1,2*n)
    assert Q(Cmax,d*d)==Q(1,4)
    Z=[sum(row) for row in L]
    assert sorted(set(Z))==[d-d//16,d+d//16]
    assert sum(Z)==n*d and prod(Z)*2>d**n
    sup=sum(1-prod(1-Q(row[j],v) for v,row in zip(Z,L)) for j in range(n))
    assert sup>n//2
    exact=block_formula(h,d)**(n//h)
    assert exact >= d**n * (1 << (n//2)) // (8*16)
    assert d**n * (1 << 172) < exact < d**n * (1 << 173)
    print("row-only complete-component example",n,d,"row energy",Q(Emax,d*d),
          "column energy",Q(Cmax,d*d),"column violation factor",Cmax//Emax)
    print("row-only exact exponent floor(log2(#IT/d^n))",(exact//d**n).bit_length()-1,
          "paper guarantee exponent",n//2-7,
          "floor expected occupied under a cut",sup.numerator//sup.denominator)
