"""A158110: independent orbit and low-degree series replay (standard Python)."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
import hashlib
import json


def cube_census():
    coords = tuple(product(range(2), repeat=3))
    to_index = {p: i for i, p in enumerate(coords)}
    colorings = frozenset(product(range(2), repeat=8))
    orbits = set()
    for c in colorings:
        orbit = frozenset(
            tuple(c[to_index[tuple((pi + hi) % 2 for pi, hi in zip(p, h))]]
                  for p in coords)
            for h in coords
        )
        assert c in orbit and orbit <= colorings
        orbits.add(orbit)
    assert sum(map(len, orbits)) == len(colorings)
    assert set().union(*orbits) == colorings
    orbit_counts = Counter(map(len, orbits))
    point_counts = {size: size * count for size, count in orbit_counts.items()}
    assert orbit_counts == {1: 2, 2: 7, 4: 14, 8: 23}
    assert point_counts == {1: 2, 2: 14, 4: 56, 8: 184}
    return dict(sorted(orbit_counts.items())), dict(sorted(point_counts.items()))


def check_series(q, m, limit):
    """Compare Euler product (nonnegative integer factors) and F' = L' F."""
    f = [0] + [q ** (n ** m) for n in range(1, limit + 1)]
    p = [0] * (limit + 1)
    b = [0] * (limit + 1)
    for n in range(1, limit + 1):
        p[n] = f[n] - sum(p[d] for d in range(1, n) if n % d == 0)
        b[n], rem = divmod(p[n], n)
        assert rem == 0 and b[n] >= 0, (q, m, n)

    prod = [1] + [0] * limit
    for d in range(1, limit + 1):
        if b[d] == 0:
            continue
        nxt = [0] * (limit + 1)
        for k in range(limit // d + 1):
            bcoef = comb(b[d] + k - 1, k)
            for i in range(limit - d*k + 1):
                nxt[i + d*k] += prod[i] * bcoef
        prod = nxt

    rec = [Fraction(1)]
    for n in range(1, limit + 1):
        rec.append(sum(f[k] * rec[n-k] for k in range(1, n + 1)) / n)
    assert rec == prod, (q, m)
    return b, prod


def main():
    orbit_counts, point_counts = cube_census()
    b, series = check_series(2, 3, 6)
    assert b[1:4] == [2, 127, 44739242]
    assert series[:7] == [
        1, 2, 130, 44739500, 4611686018516874838,
        8507059173023461595807737228465099196,
        17552048611426197782986337964292523732529439672780432120964458900,
    ]
    packet = []
    for q in range(5):
        for m in range(5):
            bb, aa = check_series(q, m, 12)
            packet.append([q, m, [hex(x) for x in bb], [hex(x) for x in aa]])
    print("translation_orbits", orbit_counts)
    print("colorings_by_orbit_size", point_counts)
    print("quadratic_and_cubic_coefficients", series[2:4])
    print("matching_rational_vs_integer_recursions", len(packet)*13)
    print("sha256_hex_packet", hashlib.sha256(json.dumps(packet, separators=(",", ":")).encode()).hexdigest())


if __name__ == "__main__":
    main()
