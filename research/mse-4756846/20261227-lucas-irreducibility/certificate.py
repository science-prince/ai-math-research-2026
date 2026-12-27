"""Exact auxiliary Lucas norm certificates for MSE 4756846; no prime witnesses."""
from math import isqrt, prod
from hashlib import sha256

ROWS = (
    (53, 119218851371, 119218851371, 6, 36840651124, (2,5,17,53,109,233,521)),
    (73, 1803423556807921, 151549, 2, 68610, (2,2,3,73,173)),
    (107, 22997334743627409910279, 47927441, 3, 40458140, (2,2,2,2,5,11,107,509)),
    (113, 412670427844921037470771, 412670427844921037470771, 2, 127522175280061111090224, (2,3,5,7,7,13,29,37,113,281,797,14503,54833)),
)

def lucas(p):
    a, b = 2, 1
    for _ in range(p):
        a, b = b, a + b
    return a

def small_prime(r):
    return r >= 2 and all(r % d for d in range(2, isqrt(r) + 1))

def verify():
    h = sha256()
    for p, L, q, a, x, factors in ROWS:
        assert small_prime(p) and all(map(small_prime, factors))
        assert prod(factors) == q - 1 and pow(a, q - 1, q) == 1
        residues = tuple((r, pow(a, (q - 1) // r, q)) for r in sorted(set(factors)))
        assert all(value != 1 for _, value in residues)
        # Multiplicative-order (Lucas) proof: a mod q has order q-1; hence
        # q-1 units exist in Z/qZ and q is prime. No PRP assumption.
        assert lucas(p) == L and L % q == 0 and (L // q) % q != 0
        assert q % p == 1 and q % 5 in (1, 4)
        assert x % q not in (0, 1) and (x*x-x-1) % q == 0
        assert pow(x, p, q) == 1 and (1+x*x) % q != 0
        row = f"{p}\t{L}\t{q}\t{a}\t{x}\t{residues}\n"
        h.update(row.encode())
        print(row, end="")
    print("rows_sha256", h.hexdigest())

if __name__ == "__main__":
    verify()
