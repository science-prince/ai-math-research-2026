"""Diagnostic only: this does not substitute for the Lean kernel certificate."""

from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import re
import sys


task_root = Path(__file__).resolve().parent.parent
source_path = task_root / "EightVertexObstruction.lean"
source_bytes = source_path.read_bytes()
source_text = source_bytes.decode("utf-8-sig")
table_text = source_text.split("def edgeTable", 1)[1].split("def graph", 1)[0]
listed = [tuple(map(int, pair)) for pair in re.findall(r"s\((\d+),\s*(\d+)\)", table_text)]
edges = {tuple(sorted(pair)) for pair in listed}
expected = {
    tuple(sorted((u, (u + step) % 8)))
    for u in range(8)
    for step in (1, 4)
}
assert len(listed) == len(edges) == 12
assert edges == expected
assert all(0 <= u < v < 8 for u, v in edges)
triangles = [
    vertices
    for vertices in combinations(range(8), 3)
    if all(tuple(sorted(pair)) in edges for pair in combinations(vertices, 2))
]
assert not triangles
histogram = Counter(
    sum(colors[u] == colors[v] for u, v in edges)
    for colors in product((False, True), repeat=8)
)
assert min(histogram) == 2
assert sum(histogram.values()) == 256
tight_text = source_text.split("def tightColor", 1)[1].split("def tightDeletion", 1)[0]
tight = tuple(word == "true" for word in re.findall(r"\b(?:false|true)\b", tight_text))
assert len(tight) == 8
tight_mono = {edge for edge in edges if tight[edge[0]] == tight[edge[1]]}
assert tight_mono == {(0, 7), (3, 4)}
assert all(tight[u] != tight[v] for u, v in edges - tight_mono)
for removed in [set()] + [{edge} for edge in edges]:
    assert not any(
        all(colors[u] != colors[v] for u, v in edges - removed)
        for colors in product((False, True), repeat=8)
    )
forbidden = re.findall(
    r"\b(?:sorry|admit|axiom|native_decide)\b|decide\s+\+native|\bimplemented_by\b",
    source_text,
)
assert not forbidden
public_theorems = re.findall(
    r"^(?:@\[[^\]]+\]\s*)?theorem\s+(\w+)", source_text, re.MULTILINE
)
report = {
    "scope": "Eight-vertex Mobius ladder diagnostic; no assertion about Erdos 151 or adaptive colorability",
    "source": str(source_path),
    "source_sha256": sha256(source_bytes).hexdigest(),
    "python_executable": sys.executable,
    "checked_utc": datetime.now(timezone.utc).isoformat(),
    "numeric_sanity_passed": True,
    "lean_kernel_verified": False,
    "kernel_status": "Pending main-agent scheduled invocation of topic12/verify.ps1",
    "proof_authority": "The diagnostic is not a proof certificate. The Lean source must pass kernel compilation and an axiom audit.",
    "vertex_count": 8,
    "edge_count": 12,
    "edges": sorted(edges),
    "triangles": triangles,
    "coloring_count": sum(histogram.values()),
    "monochromatic_edge_histogram": dict(sorted(histogram.items())),
    "minimum_monochromatic_edges": min(histogram),
    "tight_coloring": tight,
    "tight_monochromatic_edges": sorted(tight_mono),
    "minimum_bipartizing_edge_deletions": 2,
    "forbidden_source_tokens": forbidden,
    "public_theorems": ["Erdos151Eight." + name for name in public_theorems],
}
report_path = Path(__file__).with_name("eight-sanity.json")
report_path.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
print(json.dumps({
    "numeric_sanity_passed": True,
    "lean_kernel_verified": False,
    "edge_count": 12,
    "triangle_count": 0,
    "coloring_count": 256,
    "monochromatic_edge_histogram": dict(sorted(histogram.items())),
    "source_sha256": report["source_sha256"],
    "report": str(report_path),
}, ensure_ascii=False, indent=2))
