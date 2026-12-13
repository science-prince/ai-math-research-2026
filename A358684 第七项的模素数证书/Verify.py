"""Independent integer check. Standard library only. Not a Lean acceptance record."""
from math import gcd, isqrt
from hashlib import sha256
from pathlib import Path

A = 59649589127497217
B = 5704689200685129054721
STEPS = [
    (52673, 823, 101),
    (1896229, 52673, 26),
    (18533742247, 1896229, 478),
    (116503103764643, 18533742247, 2235),
    (A, 116503103764643, 55),
    (55515497, 6939437, 6),
    (733803839347, 55515497, 1146),
    (B, 733803839347, 2500924644267550558591),
]
assert __debug__, "do not pass -O"
src = (Path(__file__).resolve().parent / 'proofs/OeisA358684.a_7.lean').read_bytes()
print("SOURCE SHA256", sha256(src).hexdigest())
assert src.decode().count("P ") >= 8
primes = set()
for p in (823, 6939437):
    assert p > 1 and all(p % i != 0 for i in range(2, isqrt(p)+1))
    primes.add(p)
    print(f"{p}: {p.bit_length()} bits; trial divisors 2..{isqrt(p)}")
for p, q, d in STEPS:
    assert f"P {q} {d} (" in " ".join(src.decode().split())
    assert q in primes and 1 < p < q*q
    assert gcd(d,p) == 1 and pow(d+1,q,p) == 1
    primes.add(p)
    print("PASS", p, q, d)
assert A in primes and B in primes and A <= B and A * B == (1 << 128) + 1
assert (1 << 55) < A < (1 << 56) and 128 - (A.bit_length() - 1) == 73
print("F7=A*B; 2^55<A<2^56; A358684(7)=73")
