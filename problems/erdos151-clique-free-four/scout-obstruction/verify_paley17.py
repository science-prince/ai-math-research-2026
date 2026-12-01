"""Independent finite checks for the explicit Paley17 Lean example.

Construct adjacency from quadratic residues, rather than trusting the Lean
literal difference table. This finite computation is not a Lean verdict.
"""

import hashlib
import json
import sys
from itertools import combinations
from pathlib import Path


def main():
    p = 17
    residues = {x * x % p for x in range(1, p)}
    assert residues == {1, 2, 4, 8, 9, 13, 15, 16}
    adj = lambda x, y: (y - x) % p in residues
    edges = list(combinations(range(p), 2))
    edges = [(x, y) for x, y in edges if adj(x, y)]
    degrees = [sum(adj(x, y) for y in range(p)) for x in range(p)]
    assert degrees == [8] * p
    triangles = [t for t in combinations(range(p), 3)
                 if all(adj(x, y) for x, y in combinations(t, 2))]
    four_cliques = [t for t in combinations(range(p), 4)
                    if all(adj(x, y) for x, y in combinations(t, 2))]
    independent_fours = [t for t in combinations(range(p), 4)
                         if all(not adj(x, y) for x, y in combinations(t, 2))]
    assert not four_cliques and not independent_fours
    red = {1, 4, 13, 16}
    color = lambda x, y: (y - x) % p in red
    assert all(color(x, y) == color(y, x) for x in range(p) for y in range(p))
    assert all(len({color(x, y) for x, y in combinations(t, 2)}) == 2
               for t in triangles)
    order = [pow(2, i, p) for i in range(8)]
    wagner = {tuple(sorted((i, (i + 1) % 8))) for i in range(8)}
    wagner |= {(i, i + 4) for i in range(4)}
    for v in range(p):
        link = [(v + x) % p for x in order]
        assert len(set(link)) == 8
        assert set(link) == {w for w in range(p) if adj(v, w)}
        assert {(i, j) for i, j in combinations(range(8), 2)
                if adj(link[i], link[j])} == wagner
    assert all(adj(3 * x % p, 3 * y % p) == (x != y and not adj(x, y))
               for x in range(p) for y in range(p))
    source = Path(__file__).with_name("Paley17.lean")
    result = {
        "status": "passed",
        "scope": "Independent exhaustive finite checks, not a Lean verdict or a universal theorem",
        "python_executable": sys.executable,
        "construction": "nonzero squares modulo 17",
        "vertices": p,
        "edges": len(edges),
        "triangles": len(triangles),
        "degree": 8,
        "red_edges": sum(color(x, y) for x, y in edges),
        "four_cliques": len(four_cliques),
        "independent_four_sets": len(independent_fours),
        "all_seventeen_links_wagner": True,
        "no_monochromatic_triangle": True,
        "not_five_colorable_by_independent_set_count": True,
        "lean_source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    }
    output = source.with_name("paley17-finite-check.json")
    output.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
