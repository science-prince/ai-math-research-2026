"""Supplementary integer certificate; the Lean kernel remains the proof checker."""
import argparse
import json
from math import factorial, isqrt
from pathlib import Path


def prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


negative = {
    1: [(2, 1)], 2: [(3, 1)], 3: [(7, 1)], 4: [(5, 2)],
    5: [(11, 2)], 6: [(7, 1), (103, 1)], 7: [(71, 2)],
    10: [(11, 1), (329891, 1)], 11: [(39916801, 1)],
    12: [(13, 2), (2834329, 1)],
}
witnesses = {8: 61, 9: 71, 13: 83, 14: 23, 15: 59, 16: 61, 17: 661}
records = [{"m": 0, "ehs": False, "reason": "fails m >= 1"}]
for m, factors in negative.items():
    product = 1
    for q, a in factors:
        assert prime(q) and a > 0
        assert q % m == 1 % m
        product *= q ** a
    assert product == factorial(m) + 1
    records.append({"m": m, "ehs": False, "factorial_plus_one": product,
                    "prime_factorization": factors, "residues": [q % m for q, _ in factors]})
for m, p in witnesses.items():
    value = factorial(m) + 1
    assert m >= 1 and prime(p) and p % m != 1 % m and value % p == 0
    records.append({"m": m, "ehs": True, "prime_witness": p,
                    "residue": p % m, "factorial_plus_one": value,
                    "quotient": value // p})
assert {r["m"] for r in records} == set(range(18))
prefix = sorted(witnesses)
assert prefix == [8, 9, 13, 14, 15, 16, 17]
counts = {str(m): sum(n < m for n in prefix) for m in prefix}
assert list(counts.values()) == list(range(7))
result = {"scope": "supplementary deterministic integer recalculation, not a Lean verdict",
          "prefix": prefix, "predecessor_counts": counts,
          "certificate": sorted(records, key=lambda r: r["m"])}
parser = argparse.ArgumentParser()
parser.add_argument("--out", type=Path)
args = parser.parse_args()
payload = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
if args.out:
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(payload, encoding="utf-8", newline="\n")
print(payload)
