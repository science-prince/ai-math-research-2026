#!/usr/bin/env python3
"""Exact tests (no floating point). The asymptotic theorem is a paper proof."""
from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb, isqrt


def erat(n):
    a = bytearray(b"\x01") * (n+1)
    a[:2] = b"\x00\x00"
    for p in range(2, isqrt(n)+1):
        if a[p]:
            a[p*p:n+1:p] = b"\x00" * (((n-p*p)//p)+1)
    return [i for i, b in enumerate(a) if b]


def trial(n):
    ps = [2]
    for k in range(3, n+1, 2):
        for p in ps:
            if p*p > k:
                ps.append(k)
                break
            if k % p == 0:
                break
    return ps


N = 32768
M = 2*N
pool = erat(4*M)
K = bisect_right(pool, M) - bisect_right(pool, M//2)
cap = pool[3*K-1]
ps = pool[:bisect_right(pool, cap)]
assert trial(cap) == ps
flags = set(ps)
pi = [0] * (cap+1)
for x in range(1, cap+1):
    pi[x] = pi[x-1] + (x in flags)
d = [pi[x]-pi[x//2] for x in range(cap+1)]
assert d[M] == K
f = d.copy()
for x in range(cap-1, -1, -1):
    f[x] = min(f[x], f[x+1])
R = {x for x in range(1, M+1) if f[x] > f[x-1]}
assert len(R) == f[M] and R <= flags
# Independent forward event implementation of last violated level:
# R_k = 1 + max{y : pi(y) - pi(y//2) < k}. Laishram supplies the cap.
events = sorted([(p, 1) for p in ps]+[(2*p, -1) for p in ps if 2*p <= cap])
last = {}
w = 0
for x, dx in events:
    last[w] = x-1
    w += dx
last[w] = cap
r_forward = []
running = -1
for k in range(1, K+1):
    running = max(running, last.get(k-1, -1))
    r_forward.append(running+1)
assert sorted(R) == [r for r in r_forward if r <= M]
assert sorted(R)[:10] == [2,11,17,29,41,47,59,67,71,97]
print("certified cutoff", M, "K", K, "p_3K", cap, "prime counts", pi[M], pi[cap], "Ramanujan", len(R), "events", len(events))

# Direct unordered prime pairs via a monotone cutoff. The arrays are
# R-R, N-N, smaller-R mixed, smaller-N mixed respectively.
half = ps[:bisect_right(ps, M)]
bycol = [[0]*(N+1) for _ in range(4)]
pairs = 0
for i, p in enumerate(half):
    if p+p > M:
        break
    cap_i = bisect_right(half, M-p)
    for j in range(i, cap_i):
        q = half[j]
        if (p+q) % 2:
            continue
        typ = {(True,True): 0, (False,False): 1, (True,False): 2, (False,True): 3}[p in R,q in R]
        bycol[typ][(p+q)//2] += 1
        pairs += 1


def packed(items):
    data = bytearray(2*(M+1))
    for a in items:
        data[2*a] = 1
    return int.from_bytes(data, "little")


def coeffs(a, b):
    f = a*b
    f &= (1 << (16*(M+1)))-1
    data = f.to_bytes(2*(M+1), "little")
    return [data[4*k]+256*data[4*k+1] for k in range(N+1)]


Qset = set(half)-R
rp, qp = packed(R), packed(Qset)
rr, nn, rn = coeffs(rp,rp), coeffs(qp,qp), coeffs(rp,qp)
assert max(rr+nn+rn) < 2**16 and len(half) < 2**16
for k in range(N+1):
    assert rr[k]+(k in R) == 2*bycol[0][k]
    assert nn[k]+(k in Qset) == 2*bycol[1][k]
    assert rn[k] == bycol[2][k]+bycol[3][k]
assert bycol[0][29] == 3  # OEIS A204814 example
zeros = [n for n in range(1, N+1) if bycol[0][n] == 0]
assert len(zeros) == 95 and zeros[-1] == 1312
last_bounded = {v: n for n, v in enumerate(bycol[0][1:], 1)}
# Compare a few pre-existing A205301 bounded maxima, including inversion.
assert [last_bounded[k] for k in range(6)] == [1312,1501,2446,2776,4381,3676]
print("even unordered pairs", pairs, "dual coefficient checks", 3*(N+1), "known zero count", len(zeros),
      "last zero within range", zeros[-1])
for a,b in [(1,512),(1025,2048),(4097,8192),(16385,32768),(24577,32768)]:
    vals = [sum(row[a:b+1]) for row in bycol]
    print("bounded half-sum interval", a, b, "RR NN Rsmall Nsmall", *vals, "orientation excess", vals[3]-vals[2])
print("bounded multiplicity 0..5 maxima", *(last_bounded[k] for k in range(6)))

# Exhaustive finite profiles: restrict to the given cap, not a claim of
# infinite Ramanujan classification for finite input sequences.
checks = 0
for mask in range(1<<11):
    z = [0]
    for n in range(1, 12):
        z.append(z[-1]+bool(mask & (1<<(n-1))))
    a = [z[n]-z[n//2] for n in range(12)]
    f = [min(a[n:]) for n in range(12)]
    r = [next((n for n in range(12) if f[n] >= j), None) for j in range(1, f[-1]+1)]
    ff = [sum(x <= n for x in r) for n in range(12)]
    assert f == ff
    for n in range(1, 12):
        assert 0 <= f[n]-f[n-1] <= z[n]-z[n-1]
        assert z[n]-f[n] >= z[n-1]-f[n-1]
        checks += 1
print("abstract truncated threshold steps", checks)

# Independent exact shift expansion. n tag = non-Ramanujan complement.
def expand(word):
    fx = {0:1}
    for c in word:
        g = defaultdict(int)
        for k, v in fx.items():
            if c == "r":
                g[k] += v
                g[k+1] -= v
            else:
                g[k+1] += v
        fx = dict(g)
    return fx


ns = 0
for depth in range(11):
    for w in product("rn", repeat=depth):
        r = w.count("r")
        n = depth-r
        coeff = expand(w)
        assert coeff == {n+j:(-1)**j*comb(r,j) for j in range(r+1)}
        mass = sum(Q(v,2**j) for j,v in coeff.items())
        slope = sum(Q(j*v,2**j) for j,v in coeff.items())
        assert mass == Q(1,2**depth) and slope == (n-r)*mass
        ns += 1
print("iterated shift polynomials", ns)


def coeff_series(d, n, u, ell):
    return [sum(Q((-1)**j * comb(d-n,j), 2**(n+j)) * ((n+j)*ell-u)**k
                for j in range(d-n+1)) for k in range(4)]


def mult(x,y,j):
    return sum(x[k]*y[j-k] for k in range(j+1))


cz = eq = ex = 0
for d0 in range(1, 8):
    for a in range(d0+1):
        for b in range(a, d0+1):
            for iu, iv in product(range(4), repeat=2):
                u, v, e = Q(-8-iu,5), Q(-iv,7), Q(7,10)
                su, sv = coeff_series(d0,a,u,e), coeff_series(d0,a,v,e)
                tu, tv = coeff_series(d0,b,u,e), coeff_series(d0,b,v,e)
                c = [mult(tu,sv,j)-mult(su,tv,j) for j in range(4)]
                assert c[:3] == [0,0,Q(1,4**d0)*2*(b-a)*e*(v-u)]
                if a == b:
                    assert c[3] == 0
                    eq += 1
                if d0 == 1 and a == 0 and b == 1:
                    assert c[3] == -e*(v-u)*(u+v-e)
                    for L in map(Q,(3,5,9,101)):
                        p,q = L+u,L+v
                        smallR,smallN = 1/p-Q(1,2)/(p-e),Q(1,2)/(p-e)
                        largeR,largeN = 1/q-Q(1,2)/(q-e),Q(1,2)/(q-e)
                        assert smallN*largeR - smallR*largeN == e*(q-p)/(2*p*q*(p-e)*(q-e)) > 0
                        ex += 1
                cz += 1
print("exact Laurent orientation fixtures", cz, "equal-score", eq, "exact positive identities", ex)
