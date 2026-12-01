"""Exact eight-vertex triangle-free link research; Python stdlib only.

Run using D:\\Anaconda3\\envs\\selfcontrol\\python.exe research.py --classify --certificates
All files written by this program are below this script's directory.
Bit i of a coloring is the color of edge i; bit v of a vertex mask is d(v).
"""

from __future__ import annotations

import argparse
from collections import Counter, deque
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys
import time
import urllib.request

ROOT = Path(__file__).resolve().parent
N = 8
PAIRS = [(u, v) for v in range(N) for u in range(v)]
M8_EDGES = [(i, i + 1) for i in range(7)] + [(0, 7)] + [(i, i + 4) for i in range(4)]
FULL_ASSIGNMENTS = (1 << (1 << N)) - 1


def write_json(name, value):
    (ROOT / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def violation_masks(edges):
    return [
        [sum(1 << d for d in range(1 << N) if (d >> u & 1) == c and (d >> v & 1) == c) for c in (0, 1)]
        for u, v in edges
    ]


def truth_table_bad_masks(edges):
    """Exhaust all colorings; use 256-bit sets for all vertex assignments."""
    violations = violation_masks(edges)
    bad = []
    for c in range(1 << len(edges)):
        excluded = 0
        for i in range(len(edges)):
            excluded |= violations[i][c >> i & 1]
        if excluded == FULL_ASSIGNMENTS:
            bad.append(c)
    return bad


def first_assignment(allowed):
    return (allowed & -allowed).bit_length() - 1


def fetch_dataset():
    data = ROOT / "data"
    data.mkdir(exist_ok=True)
    records = []
    for filename in ("graphs.html", "graph8.g6"):
        url = "https://users.cecs.anu.edu.au/~bdm/data/" + filename
        target = data / filename
        if not target.exists():
            with urllib.request.urlopen(url, timeout=30) as response:
                target.write_bytes(response.read())
        payload = target.read_bytes()
        records.append({"file": "data/" + filename, "url": url, "bytes": len(payload), "sha256": hashlib.sha256(payload).hexdigest()})
    write_json("sources.json", {"downloaded_utc_date": "2026-11-30", "records": records})
    print(json.dumps(records, indent=2), flush=True)


def graph_mask(edges):
    lookup = {edge: i for i, edge in enumerate(PAIRS)}
    return sum(1 << lookup[tuple(sorted(edge))] for edge in edges)


def mask_edges(mask):
    return [edge for i, edge in enumerate(PAIRS) if mask >> i & 1]


def adjacency(mask):
    result = [0] * N
    for i, (u, v) in enumerate(PAIRS):
        if mask >> i & 1:
            result[u] |= 1 << v
            result[v] |= 1 << u
    return result


def triangle_free(mask):
    adj = adjacency(mask)
    return all(not (adj[u] & adj[v]) for u, v in mask_edges(mask))


def graph6_encode(mask):
    bits = [int(mask >> i & 1) for i in range(len(PAIRS))]
    bits += [0] * ((-len(bits)) % 6)
    return chr(N + 63) + "".join(chr(63 + sum(bits[i + j] << (5 - j) for j in range(6))) for i in range(0, len(bits), 6))


def graph6_decode(line):
    assert ord(line[0]) - 63 == N, "Only order eight is permitted in this study"
    bits = [(ord(char) - 63) >> j & 1 for char in line[1:] for j in range(5, -1, -1)]
    assert len(bits) >= len(PAIRS)
    assert all(b == 0 for b in bits[len(PAIRS):])
    return sum(bits[i] << i for i in range(len(PAIRS)))


@lru_cache(maxsize=100000)
def canonical_mask(mask):
    """Exact individualization/refinement; only provable twin automorphisms pruned.

    At a leaf, the vertex order gives an actual relabeling of the input graph.
    Refinement and cell selection are invariant under isomorphism. All choices
    in the selected cell are explored, except vertices interchanged by a twin
    transposition. Thus the minimum leaf encoding is a complete invariant.
    """
    adj = adjacency(mask)
    degree_cells = {}
    for v in range(N):
        degree_cells.setdefault(adj[v].bit_count(), []).append(v)
    initial = tuple(tuple(degree_cells[d]) for d in sorted(degree_cells))

    def refine(partition):
        while True:
            cell_masks = [sum(1 << v for v in cell) for cell in partition]
            new = []
            for cell in partition:
                groups = {}
                for v in cell:
                    key = tuple((adj[v] & c).bit_count() for c in cell_masks)
                    groups.setdefault(key, []).append(v)
                new.extend(tuple(groups[key]) for key in sorted(groups))
            new = tuple(new)
            if new == partition:
                return new
            partition = new

    def visit(partition):
        partition = refine(partition)
        cell_index = next((i for i, c in enumerate(partition) if len(c) > 1), None)
        if cell_index is None:
            order = [cell[0] for cell in partition]
            return sum(((adj[order[u]] >> order[v]) & 1) << i for i, (u, v) in enumerate(PAIRS))
        cell = partition[cell_index]
        representatives = []
        answer = None
        for v in cell:
            if any((adj[v] & ~(1 << w)) == (adj[w] & ~(1 << v)) for w in representatives):
                continue
            representatives.append(v)
            rest = tuple(w for w in cell if w != v)
            child = partition[:cell_index] + ((v,), rest) + partition[cell_index + 1:]
            key = visit(child)
            answer = key if answer is None else min(answer, key)
        return answer

    return visit(initial)


@lru_cache(maxsize=None)
def coloring_columns(m):
    # Bit c in column[i][b] is one iff edge-coloring c has bit i equal to b.
    full = (1 << (1 << m)) - 1
    columns = []
    for i in range(m):
        zero = full // ((1 << (1 << i)) + 1)
        columns.append((zero, full ^ zero))
    return full, columns


def exact_adaptability(mask):
    """Exhaustively cover every edge-coloring by its satisfying assignments.

    For fixed d, monochromatic edge uv forces c(uv)=1-d(u); edges crossing
    d impose no restriction. The resulting subcube is computed exactly as
    an integer bitset, not sampled. The union is the complete good set.
    """
    edges = mask_edges(mask)
    full, columns = coloring_columns(len(edges))
    covered = 0
    cover_assignments = []
    for d in range(1 << N):
        cube = full
        for i, (u, v) in enumerate(edges):
            du, dv = d >> u & 1, d >> v & 1
            if du == dv:
                cube &= columns[i][1 - du]
        if cube & (full ^ covered):
            cover_assignments.append(d)
            covered |= cube
        if covered == full:
            break
    bad = full ^ covered
    return {
        "adaptable": bad == 0,
        "bad_coloring_count": bad.bit_count(),
        "first_bad_coloring_mask": first_assignment(bad) if bad else None,
        "cover_assignments": cover_assignments,
    }


def min_bipartization_edges(mask):
    edges = mask_edges(mask)
    return min(sum((d >> u & 1) == (d >> v & 1) for u, v in edges) for d in range(1 << N))


def best_side(mask):
    edges = mask_edges(mask)
    return min(
        ((sum((d >> u & 1) == (d >> v & 1) for u, v in edges), d) for d in range(1 << N)),
    )[1]


def find_embedding(source, target, induced=False):
    """Backtracking injection, independent of canonical labeling."""
    sa, ta = adjacency(source), adjacency(target)
    sd, td = [x.bit_count() for x in sa], [x.bit_count() for x in ta]
    candidates = [[w for w in range(N) if (td[w] == sd[v] if induced else td[w] >= sd[v])] for v in range(N)]
    order = sorted(range(N), key=lambda v: (len(candidates[v]), -sd[v], v))
    mapping = [-1] * N

    def search(k, used):
        if k == N:
            return mapping.copy()
        v = order[k]
        for w in candidates[v]:
            if used >> w & 1:
                continue
            if any(
                ((sa[v] >> u & 1) != (ta[w] >> mapping[u] & 1)) if induced
                else ((sa[v] >> u & 1) and not (ta[w] >> mapping[u] & 1))
                for u in order[:k]
            ):
                continue
            mapping[v] = w
            result = search(k + 1, used | (1 << w))
            if result is not None:
                return result
            mapping[v] = -1
        return None

    return search(0, 0)


def implication_paths(edges, colors):
    arcs = [[] for _ in range(2 * N)]
    for i, ((u, v), c) in enumerate(zip(edges, colors)):
        arcs[2 * u + c].append((2 * v + 1 - c, i))
        arcs[2 * v + c].append((2 * u + 1 - c, i))

    def path(source, target):
        queue = deque([source])
        previous = {source: None}
        while queue:
            node = queue.popleft()
            if node == target:
                result = []
                while previous[node] is not None:
                    prev, edge_index = previous[node]
                    result.append({"from_literal": [prev // 2, prev % 2], "to_literal": [node // 2, node % 2], "edge_index": edge_index})
                    node = prev
                return list(reversed(result))
            for nxt, edge_index in arcs[node]:
                if nxt not in previous:
                    previous[nxt] = (node, edge_index)
                    queue.append(nxt)
        return None

    for v in range(N):
        forward, backward = path(2 * v, 2 * v + 1), path(2 * v + 1, 2 * v)
        if forward is not None and backward is not None:
            return {"contradictory_vertex": v, "zero_implies_one": forward, "one_implies_zero": backward}
    raise AssertionError("Formula is satisfiable")


STRUCTURES = {
    "G?Ce^_": {
        "id": "F1",
        "name": "Four-path theta(2,2,3,3)",
        "description": "Two degree-four branch vertices joined by four internally disjoint paths of lengths 2,2,3,3",
        "branch_vertices": [6, 7],
        "branch_paths": [[6, 0, 7], [6, 1, 7], [6, 4, 3, 7], [6, 5, 2, 7]],
        "M8_subgraph": False,
    },
    "G?LTMO": {
        "id": "F2",
        "name": "K4 with a four-cycle subdivided once on each edge",
        "description": "K4 branch vertices 4,5,6,7; matching 4-7 and 5-6 remains direct; the complementary four-cycle has length-two edges",
        "branch_vertices": [4, 5, 6, 7],
        "branch_paths": [[4, 7], [5, 6], [4, 2, 6], [4, 3, 5], [5, 1, 7], [6, 0, 7]],
        "M8_subgraph": True,
    },
    "GKCiSK": {
        "id": "F3",
        "name": "K4 with a perfect matching subdivided twice on each edge",
        "description": "K4 branch vertices 4,5,6,7; the four-cycle 4-5-7-6-4 remains direct; matching edges 4-7 and 5-6 become length-three paths",
        "branch_vertices": [4, 5, 6, 7],
        "branch_paths": [[4, 5], [4, 6], [5, 7], [6, 7], [4, 3, 0, 7], [5, 2, 1, 6]],
        "M8_subgraph": True,
    },
}


def make_certificates():
    start = time.perf_counter()
    classification = json.loads((ROOT / "classification.json").read_text(encoding="utf-8"))
    graphs = classification["graphs"]
    minimal = [g for g in graphs if g.get("edge_minimal_nonadaptable")]
    graph_index = {g["graph_mask"]: i for i, g in enumerate(graphs)}
    certificates = []
    for graph in graphs:
        mask = graph["graph_mask"]
        if graph["adaptable"]:
            side = best_side(mask)
            exceptional = [list(edge) for edge in graph["edges"] if (side >> edge[0] & 1) == (side >> edge[1] & 1)]
            assert len(exceptional) <= 1
            certificates.append({"graph6": graph["graph6"], "kind": "near_bipartite", "side_mask": side, "exceptional_edges": exceptional})
        else:
            embeddings = []
            for source in minimal:
                permutation = find_embedding(source["graph_mask"], mask)
                if permutation is not None:
                    embeddings.append({"obstruction_id": STRUCTURES[source["graph6"]]["id"], "vertex_map": permutation})
            assert embeddings
            certificates.append({"graph6": graph["graph6"], "kind": "contains_obstruction", "embeddings": embeddings})
    write_json("compact-certificates.json", {
        "definition": "side_mask bit v is side(v); exceptional edges have both ends on the same side. Vertex map index v gives its target image.",
        "near_bipartite_solver": "With exceptional edge uv of side t and color b, set d(v)=side(v) xor t xor (1-b). With no exceptional edge use d=side.",
        "graphs": certificates,
    })
    obstruction_certificates = []
    deletion_tables = ROOT / "deletion-tables"
    deletion_tables.mkdir(exist_ok=True)
    for graph in minimal:
        edges = [tuple(e) for e in graph["edges"]]
        m = len(edges)
        structure = STRUCTURES[graph["graph6"]]
        bad = truth_table_bad_masks(edges)
        assert len(bad) == graph["bad_coloring_count"]
        violations = violation_masks(edges)
        bad_certificates = []
        for color in bad:
            colors = [color >> i & 1 for i in range(m)]
            witnesses = []
            for removed in range(m):
                excluded = 0
                for i in range(m):
                    if i != removed:
                        excluded |= violations[i][colors[i]]
                assert excluded != FULL_ASSIGNMENTS
                witnesses.append(first_assignment(FULL_ASSIGNMENTS ^ excluded))
            bad_certificates.append({"color_mask": color, "colors": colors, "unsat_certificate": implication_paths(edges, colors), "clause_deletion_assignment_masks": witnesses})
        table_bytes = bytearray()
        deletions = []
        for removed in range(m):
            subedges = edges[:removed] + edges[removed + 1:]
            submask = graph_mask(subedges)
            side = best_side(submask)
            exceptional = [i for i, (u, v) in enumerate(subedges) if (side >> u & 1) == (side >> v & 1)]
            assert len(exceptional) <= 1
            start_offset = len(table_bytes)
            for c in range(1 << (m - 1)):
                d = side
                if exceptional:
                    j = exceptional[0]
                    t = side >> subedges[j][0] & 1
                    b = c >> j & 1
                    if t ^ (1 - b):
                        d ^= (1 << N) - 1
                assert all(not ((d >> u & 1) == (d >> v & 1) == (c >> i & 1)) for i, (u, v) in enumerate(subedges))
                table_bytes.append(d)
            deletions.append({
                "removed_edge_index": removed,
                "removed_edge": edges[removed],
                "remaining_edge_order": subedges,
                "side_mask": side,
                "exceptional_remaining_edge_indices": exceptional,
                "assignment_table_offset_bytes": start_offset,
                "assignment_table_length_bytes": 1 << (m - 1),
            })
        table_file = "deletion-tables/" + structure["id"] + ".bin"
        (ROOT / table_file).write_bytes(table_bytes)
        cnf = "c c(edge)=0 gives (x_u or x_v); c(edge)=1 gives (-x_u or -x_v)\np cnf 8 10\n"
        for (u, v), c in zip(edges, bad_certificates[0]["colors"]):
            sign = -1 if c else 1
            cnf += f"{sign * (u + 1)} {sign * (v + 1)} 0\n"
        (ROOT / (structure["id"] + ".cnf")).write_text(cnf, encoding="ascii")
        obstruction_certificates.append({
            **structure,
            "graph6": graph["graph6"],
            "edge_order": edges,
            "degree_sequence": graph["degree_sequence"],
            "bad_color_count": len(bad),
            "all_bad_colors": bad_certificates,
            "single_edge_deletions": deletions,
            "assignment_table": {"file": table_file, "bytes": len(table_bytes), "sha256": hashlib.sha256(table_bytes).hexdigest(), "format": "unsigned byte; table offset + compressed nine-edge color mask maps to a satisfying eight-vertex assignment mask"},
        })
    write_json("obstruction-certificates.json", {"obstructions": obstruction_certificates})
    # Completeness can be verified without trusting the canonical search:
    # the finite list contains empty8 and is closed under every TF edge addition.
    closure = []
    for i, graph in enumerate(graphs):
        mask = graph["graph_mask"]
        adj = adjacency(mask)
        for edge_index, (u, v) in enumerate(PAIRS):
            if mask >> edge_index & 1 or adj[u] & adj[v]:
                continue
            augmented = mask | (1 << edge_index)
            key = canonical_mask(augmented)
            j = graph_index[key]
            permutation = find_embedding(augmented, key, induced=True)
            assert permutation is not None
            closure.append([i, edge_index, j, permutation])
    # One record per line keeps this transparent closure certificate small.
    with (ROOT / "augmentation-closure.json").open("w", encoding="utf-8") as output:
        output.write('{"record_format":["source_graph_index","added_edge_index_in_graph6_order","target_graph_index","vertex_map"],"records":[\n')
        output.write(",\n".join(json.dumps(row, separators=(",", ":")) for row in closure))
        output.write("\n]}\n")
    # Only sparse deletion subgraphs are reported here. Topic12 owns M8 orbits.
    m8_deletions = []
    original = M8_EDGES
    for i in range(len(original)):
        for j in range(i + 1, len(original)):
            kept_indices = [k for k in range(len(original)) if k not in (i, j)]
            kept = [original[k] for k in kept_indices]
            key = canonical_mask(graph_mask(kept))
            record = graphs[graph_index[key]]
            if record["adaptable"]:
                continue
            obstruction_id = STRUCTURES[record["graph6"]]["id"]
            m8_deletions.append({
                "removed_original_edge_indices": [i, j],
                "remaining_original_edge_indices": kept_indices,
                "obstruction_id": obstruction_id,
                "bad_color_masks_in_remaining_edge_order": truth_table_bad_masks(kept),
                "embedding_from_canonical_obstruction": find_embedding(key, graph_mask(kept), induced=True),
            })
    write_json("m8-deletion-analysis.json", {"scope": "Only ten-edge edge-deletion subgraphs of M8; not M8's full coloring/orbit classification", "original_M8_edge_order": original, "nonadaptable_ten_edge_deletions": m8_deletions, "other_ten_edge_deletions_count": 66 - len(m8_deletions)})
    print(json.dumps({"compact_graph_certificates": len(certificates), "near_bipartite_certificates": sum(c["kind"] == "near_bipartite" for c in certificates), "closure_records": len(closure), "minimal_obstruction_bad_pattern_certificates": sum(o["bad_color_count"] for o in obstruction_certificates), "single_edge_deletion_tables": 30, "M8_sparse_deletion_graphs": len(m8_deletions), "elapsed_seconds": time.perf_counter() - start}, indent=2), flush=True)


def generate_trianglefree_eight():
    """Fixed order eight; exhaustive edge augmentation. Never enumerate order seven."""
    levels = [{0}]
    all_masks = {0}
    attempts = 0
    while levels[-1]:
        next_level = set()
        for mask in sorted(levels[-1]):
            adj = adjacency(mask)
            for i, (u, v) in enumerate(PAIRS):
                if mask >> i & 1 or adj[u] & adj[v]:
                    continue
                attempts += 1
                next_level.add(canonical_mask(mask | (1 << i)))
        if next_level:
            print(json.dumps({"generation_edges": len(levels), "classes": len(next_level)}), flush=True)
            all_masks.update(next_level)
        levels.append(next_level)
    return sorted(all_masks, key=lambda x: (x.bit_count(), x)), attempts


def classify_all():
    start = time.perf_counter()
    generated, attempts = generate_trianglefree_eight()
    raw_lines = (ROOT / "data/graph8.g6").read_text(encoding="ascii").splitlines()
    assert len(raw_lines) == 12346
    raw = [graph6_decode(line) for line in raw_lines]
    assert len(set(raw)) == len(raw)
    filtered = [mask for mask in raw if triangle_free(mask)]
    dataset_keys = [canonical_mask(mask) for mask in filtered]
    assert len(set(dataset_keys)) == len(dataset_keys), "Dataset has isomorphic duplicates"
    assert set(dataset_keys) == set(generated), "Independent generation disagrees with downloaded catalogue"
    records = []
    for mask in generated:
        result = exact_adaptability(mask)
        records.append({
            "graph6": graph6_encode(mask),
            "graph_mask": mask,
            "vertex_count": N,
            "edge_count": mask.bit_count(),
            "edges": mask_edges(mask),
            "degree_sequence": sorted(a.bit_count() for a in adjacency(mask)),
            "minimum_edges_to_delete_for_bipartiteness": min_bipartization_edges(mask),
            **result,
        })
    by_mask = {r["graph_mask"]: r for r in records}
    nonadaptable = [r for r in records if not r["adaptable"]]
    minimal = []
    for record in nonadaptable:
        mask = record["graph_mask"]
        deletions = [canonical_mask(mask ^ (1 << i)) for i in range(len(PAIRS)) if mask >> i & 1]
        if all(by_mask[key]["adaptable"] for key in deletions):
            record["edge_minimal_nonadaptable"] = True
            minimal.append(record)
        else:
            record["edge_minimal_nonadaptable"] = False
    summary = {
        "coverage": "All triangle-free simple graphs on exactly eight vertices, up to isomorphism; all colorings via exact Boolean cubes",
        "complete_generation": "Fixed-eight-vertex edge augmentation with exact individualization/refinement canonical labeling",
        "canonical_augmentation_attempts": attempts,
        "independent_catalogue_crosscheck": {
            "source": "Brendan McKay, all 12346 eight-vertex graphs, generated with geng",
            "trianglefree_filtered": len(filtered),
            "canonical_sets_equal": True,
        },
        "trianglefree_graph_count": len(records),
        "edge_histogram": dict(sorted(Counter(r["edge_count"] for r in records).items())),
        "adaptable_count": len(records) - len(nonadaptable),
        "nonadaptable_count": len(nonadaptable),
        "nonadaptable_edge_histogram": dict(sorted(Counter(r["edge_count"] for r in nonadaptable).items())),
        "minimum_nonadaptable_edge_count": min(r["edge_count"] for r in nonadaptable),
        "edge_minimal_nonadaptable_count": len(minimal),
        "edge_minimal_nonadaptable_edge_histogram": dict(sorted(Counter(r["edge_count"] for r in minimal).items())),
        "minimal_graphs": [{k: v for k, v in r.items() if k != "cover_assignments"} for r in minimal],
        "elapsed_seconds": time.perf_counter() - start,
        "seven_vertex_enumeration_performed": False,
        "subprocesses_or_threads": 0,
    }
    write_json("classification.json", {"summary": summary, "graphs": records})
    (ROOT / "trianglefree8-canonical.g6").write_text("\n".join(r["graph6"] for r in records) + "\n", encoding="ascii")
    print(json.dumps(summary, indent=2), flush=True)
    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--classify", action="store_true")
    parser.add_argument("--certificates", action="store_true")
    args = parser.parse_args()
    if args.fetch:
        fetch_dataset()
    if args.classify:
        classify_all()
    if args.certificates:
        make_certificates()
