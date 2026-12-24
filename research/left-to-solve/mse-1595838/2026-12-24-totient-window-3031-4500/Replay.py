"""Independent exact checks of the H1 certificates. Python 3.11+ standard library.
Usage: python -B Replay.py rows.json ; do not disable assertions.
No primality or ranks above trial bounds are trusted. The linear phi interval
comparison is a separate unconditional check, not an official Lean verdict.
"""
import json, sys
from math import gcd, isqrt, prod
from hashlib import sha256
from collections import Counter

rows = json.load(open(sys.argv[1]))
assert [r[0] for r in rows] == list(range(3031, 4501))
assert {r[0] for r in rows if r[1] == 2000001} == {3031, 3703}
F = [0, 1]
for n in range(2, 4502):
    F.append(F[-2] + F[-1])
P0 = 99989
sieve = bytearray(b"\1") * (P0 + 1)
sieve[:2] = bytes(2)
for p in range(2, isqrt(P0) + 1):
    if sieve[p]:
        sieve[p * p::p] = bytes((P0 - p * p)//p + 1)
pows = []
for p in range(2, P0 + 1):
    if sieve[p]:
        z = p
        while z * p <= P0:
            z *= p
        pows.append(z)
Q = prod(pows)

def td(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))

def upper(x, L):
    P = prod(L)
    assert x % P == 0
    return x//P * prod(p-1 for p in L)

def lower(x, L, B):
    y = upper(x, L)
    k, v = 0, 1
    while v * (B+1) <= x:
        k += 1
        v *= B+1
    return y-y*k//(B+1)

def fail(u, v, U, V, B, cap):
    d = 4 if v % 2 else 2
    return B * upper(F[v],V)**d > (B + d*cap) * upper(F[u],U)**d

memo, total_gcds, total_products = set(), 0, 0
wheel_digests = {}
direct_intervals_partial = []
dirs = Counter()
report = sha256()
for n,B,cap,U,V in rows:
    assert (B,cap) in {(99989,188),(2000001,149)}
    for j,L in ((n,U),(n+1,V)):
        assert len(set(L)) == len(L)
        assert 0 < F[j] < (B+1)**(cap+1)
        assert all(p <= B and td(p) and F[j] % p == 0 for p in L)
        if B == P0 and (j,tuple(L)) not in memo:
            G = gcd(F[j],Q)
            assert pow(prod(L),22,G) == 0
            memo.add((j,tuple(L)))
            total_gcds += 1
    if B > P0:
        Ru,Rv = F[n]//prod(U),F[n+1]//prod(V)
        assert F[n] == Ru*prod(U) and F[n+1] == Rv*prod(V)
        C = Ru*Rv
        assert gcd(C,210) == 1
        whash = sha256()
        for r in range(210):
            if gcd(r,210) != 1:
                continue
            a,b=1,1
            for j in range(8192):
                a = a*(210*j+r)%C
            for j in range(8192,10240):
                b = b*(210*j+r)%C
            x,y=gcd(C,a),gcd(C,b)
            assert x == y == 1,(n,r,x,y)
            whash.update(f"{r}:{x}:{y}\n".encode())
            total_products += 10240
        wheel_digests[n] = whash.hexdigest()
        assert B < 210*10240
    a,b=fail(n,n+1,U,V,B,cap),fail(n+1,n,V,U,B,cap)
    assert a or b,(n,B)
    assert not (a and b)
    dirs[(B,"forward" if a else "backward")] += 1
    if not (lower(F[n],U,B) > upper(F[n+1],V) or lower(F[n+1],V,B) > upper(F[n],U)):
        direct_intervals_partial.append(n)
    report.update(json.dumps([n,B,cap,U,V,a,b],separators=(",",":")).encode()+b"\n")
print("registered-window 3031..4500 exact 1470/1470",dict(dirs))
print("LCM bits",Q.bit_length(),"distinct exact support gcds",total_gcds,
      "wheel modular products",total_products,"wheel digests",wheel_digests)
print("simple unconditional intervals still overlapping",direct_intervals_partial)
print("transcript SHA256",report.hexdigest())
