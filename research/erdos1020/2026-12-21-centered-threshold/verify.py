#!/usr/bin/env python3
"""Exact reproduction for the centered Erdős1020 bucket cutoff."""
import argparse
import csv
import gzip
from fractions import Fraction
from hashlib import sha256
from math import ceil, prod
from pathlib import Path

ARCHIVED_CSV_SHA256 = "463ff8f176a29b5eec9c0a94ecba9afb38a4b14c35841aed20311d7ace28f512"


def gate(s: int, rank: int, y: int) -> bool:
    if y < s + rank:
        return False
    p = prod(range(y - s + 1, y + 1))
    q = prod(range(y - rank - s + 1, y - rank + 1))
    return rank * (s + 1) * p <= ((2 * rank + 1) * s + rank) * q


def cutoff(s: int, rank: int) -> int:
    """rank is L, and the extremal conclusion is at r = L+1."""
    assert s >= 40 and rank >= 2
    low = s + rank - 1
    high = (4 * rank + 1) * s + rank
    assert gate(s, rank, high)
    while high - low > 1:
        mid = (low + high) // 2
        if gate(s, rank, mid):
            high = mid
        else:
            low = mid
    assert not gate(s, rank, high - 1) and gate(s, rank, high)
    return s + 1 + high


def affine(s: int, rank: int) -> tuple[int, int]:
    old_numer = (1443 + (1560 + s - 1) // s) * s
    m = old_numer - 30
    # Strictly certifies 1/(1-rho_infty^(-1/s)) < m/1000.
    assert 1000 * (s + 1) <= m
    assert (s + 1) * m**s < (2 * s + 1) * (m - 1000)**s
    upper = s + 1 + ceil(
        Fraction(s - 1, 2) + Fraction(rank * m, 1000) + Fraction(s, 4 * rank)
    )
    previous = s + ceil(Fraction(rank * old_numer, 1000))
    return previous, upper


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--archive-gzip", type=Path, help="Optional prior cutoffs.csv.gz.")
    args = parser.parse_args()

    for s in range(40, 300):
        old, guaranteed = affine(s, 5100)
        assert old >= guaranteed + 2
    print("260 exact slope certificates; uniform gain >=2 at L=5100.")

    assert 7 * 140**40 < 3 * 143**40
    assert Fraction(77, 57)**3 > Fraction(7, 3)
    assert Fraction(111, 71)**2 < Fraction(101, 41)

    for s, rank in [(40, 2), (40, 3), (40, 4), (299, 4), (40, 127),
                    (299, 127), (40, 5100), (299, 5100),
                    (40, 10**6), (299, 10**6)]:
        opt = cutoff(s, rank)
        old, guaranteed = affine(s, rank)
        assert opt <= guaranteed
        print(f"s={s}, L={rank}: exact={opt}, old_affine={old}, new_affine={guaranteed}")

    if args.archive_gzip:
        data = gzip.decompress(args.archive_gzip.read_bytes())
        assert sha256(data).hexdigest() == ARCHIVED_CSV_SHA256
        records = list(csv.reader(data.decode().splitlines()))
        assert len(records) == 260
        total = 0
        for expect_s, row in enumerate(records, start=40):
            s, *thresholds = map(int, row)
            assert expect_s == s and len(thresholds) == 126
            for rank, expected in enumerate(thresholds, start=2):
                y = expected - s - 1
                assert gate(s, rank, y)
                assert not gate(s, rank, y - 1)
                total += 1
        print(f"{total} archived (s,r) endpoints match the single-gate formula.")


if __name__ == "__main__":
    main()
