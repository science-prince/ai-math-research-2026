"""Independent, standard-library verifier; imports no research/generator code.

The edge-addition closure check proves completeness at order eight by
induction on the number of edges, independent of canonical labeling and the
external graph catalogue. All computation is single-threaded.
"""

from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re
import sys
import time

HERE = Path(__file__).resolve().parent
PAIRS = tuple((u, v) for v in range(8) for u in range(v))


def read(name):
    return json.loads((HERE / name).read_text(encoding="utf-8"))


def edge_set(mask):
    return frozenset(e for k, e in enumerate(PAIRS) if mask & (1 << k))


def mask_of(edges):
    edges = set(tuple(sorted(e)) for e in edges)
    assert all(e in PAIRS for e in edges)
    return sum(1 << k for k, e in enumerate(PAIRS) if e in edges)


def decode_graph6(text):
    assert len(text) == 6 and text[0] == "G"
    bits = "".join(format(ord(ch) - 63, "06b") for ch in text[1:])
    assert bits[28:] == "00"
    return sum((int(bits[k]) << k) for k in range(28))


def is_triangle_free(edges):
    neighbors = [set() for _ in range(8)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    return all(not neighbors[u].intersection(neighbors[v]) for u, v in edges)


def degree_sequence(edges):
    return sorted(sum(v in e for e in edges) for v in range(8))


def relabel(edges, permutation):
    assert sorted(permutation) == list(range(8))
    return frozenset(tuple(sorted((permutation[u], permutation[v]))) for u, v in edges)


def satisfies(edges, c, d):
    return all(((d >> u) & 1) != ((c >> k) & 1) or ((d >> v) & 1) != ((c >> k) & 1) for k, (u, v) in enumerate(edges))


def monochromatic_edges(edges, side):
    return [e for e in edges if ((side >> e[0]) & 1) == ((side >> e[1]) & 1)]


def independent_isomorphism(left, right):
    if len(left) != len(right) or degree_sequence(left) != degree_sequence(right):
        return None
    ln = [set() for _ in range(8)]
    rn = [set() for _ in range(8)]
    for u, v in left:
        ln[u].add(v)
        ln[v].add(u)
    for u, v in right:
        rn[u].add(v)
        rn[v].add(u)
    # Neighborhood degree profiles give a sound independent pruning rule.
    lprofiles = [(len(ln[v]), tuple(sorted(len(ln[w]) for w in ln[v]))) for v in range(8)]
    rprofiles = [(len(rn[v]), tuple(sorted(len(rn[w]) for w in rn[v]))) for v in range(8)]
    candidates = [[w for w in range(8) if lprofiles[v] == rprofiles[w]] for v in range(8)]
    order = sorted(range(8), key=lambda v: (len(candidates[v]), -len(ln[v]), v))
    image = [-1] * 8

    def descend(k, used):
        if k == 8:
            return list(image)
        v = order[k]
        for w in candidates[v]:
            if w in used:
                continue
            if any(((u in ln[v]) != (image[u] in rn[w])) for u in order[:k]):
                continue
            image[v] = w
            answer = descend(k + 1, used | {w})
            if answer is not None:
                return answer
        return None

    return descend(0, set())


def check_implications(edges, c, proof):
    v = proof["contradictory_vertex"]
    for key, start, end in (("zero_implies_one", (v, 0), (v, 1)), ("one_implies_zero", (v, 1), (v, 0))):
        previous = start
        assert proof[key]
        for step in proof[key]:
            a, b = tuple(step["from_literal"]), tuple(step["to_literal"])
            assert a == previous
            k = step["edge_index"]
            assert set((a[0], b[0])) == set(edges[k])
            assert a[1] == ((c >> k) & 1) and b[1] == 1 - a[1]
            previous = b
        assert previous == end


def verify_lean_payload(graphs, certificates):
    """Independently check the split source payload, NOT Lean elaboration."""
    manifest = read("lean-certificate-manifest.json")
    assert manifest["format_version"] == 2
    assert hashlib.sha256((HERE / "CatalogueCertificate.lean").read_bytes()).hexdigest() == manifest["sha256"]
    sources = {}
    for module in manifest["modules_in_dependency_order"]:
        path = (HERE / module["source"]).resolve()
        assert path.is_relative_to(HERE.resolve())
        assert path.stem == module["name"]
        assert hashlib.sha256(path.read_bytes()).hexdigest() == module["sha256"]
        sources[module["name"]] = path.read_text(encoding="utf-8")
    assert len(sources) == len(manifest["modules_in_dependency_order"])
    assert list(sources)[0:2] == ["CatalogueBase", "CatalogueData"]
    assert list(sources)[-1] == "CatalogueCertificate"
    source = (HERE / manifest["data_file"]).read_text(encoding="utf-8")
    combined = "\n".join(sources.values())
    for name, sha256 in manifest["input_sha256"].items():
        assert hashlib.sha256((HERE / name).read_bytes()).hexdigest() == sha256

    def array(name):
        match = re.search(r"private def " + re.escape(name) + r" : Array \([^\n]*\) := #\[([\s\S]*?)\]", source)
        assert match
        return [int(s.strip()) for s in match.group(1).split(",") if s.strip()]

    good = [(g, c) for g, c in zip(graphs, certificates) if g["adaptable"]]
    bad = [g for g in graphs if not g["adaptable"]]
    good_masks, sides, exception_indices = array("goodGraphMasksData"), array("goodSideMasksData"), array("goodExceptionEdgesData")
    assert good_masks == [g["graph_mask"] for g, _ in good] == manifest["good_masks"]
    assert sides == [c["side_mask"] for _, c in good] == manifest["side_masks"]
    assert exception_indices == [PAIRS.index(tuple(c["exceptional_edges"][0])) if c["exceptional_edges"] else 28 for _, c in good]
    first, second = array("edgeFirstData"), array("edgeSecondData")
    assert list(zip(first, second)) == list(PAIRS) + [(0, 0)]
    for mask, side, k in zip(good_masks, sides, exception_indices):
        for u in range(8):
            for v in range(8):
                if u == v:
                    continue
                bit_index = max(u, v) * (max(u, v) - 1) // 2 + min(u, v)
                if (mask >> bit_index) & 1 and ((side >> u) & 1) == ((side >> v) & 1):
                    assert (u == first[k] and v == second[k]) or (u == second[k] and v == first[k])
    literal_rows = []
    for name, text in sources.items():
        if name.startswith("CatalogueGood"):
            literal_rows.extend(
                tuple(map(int, row))
                for row in re.findall(
                    r"theorem goodNear_literal_(\d+) :\s+Near (\d+) (\d+) (\d+) (\d+) := by\s+decide \+kernel",
                    text))
    assert len(literal_rows) == 403
    for i, mask, side, u, v in literal_rows:
        assert 0 <= i < 403
        assert (mask, side, u, v) == (good_masks[i], sides[i], first[exception_indices[i]], second[exception_indices[i]])
    assert [row[0] for row in literal_rows] == list(range(403))

    bad_masks, colors = array("badGraphMasksData"), array("badColorMasksData")
    assert bad_masks == [g["graph_mask"] for g in bad]
    assert len(colors) == len(manifest["bad_graphs"]) == 7
    implication_steps = 0
    for i, (mask, c) in enumerate(zip(bad_masks, colors)):
        graph = bad[i]
        edges = tuple(map(tuple, graph["edges"]))
        expected_color = sum(((graph["first_bad_coloring_mask"] >> k) & 1) << PAIRS.index(e)
                             for k, e in enumerate(edges))
        assert c == expected_color
        row = manifest["bad_graphs"][i]
        assert row["graph_mask"] == mask and row["color_mask_graph6_28bit_order"] == c
        assert row["color_mask_local_edge_order"] == graph["first_bad_coloring_mask"]
        assert row["graph6"] == graph["graph6"]
        proof = row["implication_certificate"]
        check_implications(edges, graph["first_bad_coloring_mask"], proof)
        text = sources[f"CatalogueBad{i:02d}"]
        statement = re.search(
            r"theorem badViolation_row_(\d+) \(d : Vertex → Bool\) :\s+Violation (\d+) (\d+) d := by", text)
        assert statement and tuple(map(int, statement.groups())) == (i, mask, c)
        assert f"cases hstart : d {proof['contradictory_vertex']}" in text
        actual_steps = [(int(x), int(y), int(b == "true")) for x, y, b in re.findall(
            r"force_along d hn \(x := (\d+)\) \(y := (\d+)\) \(b := (true|false)\)", text)]
        expected_steps = [(s["from_literal"][0], s["to_literal"][0], s["from_literal"][1])
                          for key in ("zero_implies_one", "one_implies_zero") for s in proof[key]]
        assert actual_steps == expected_steps
        implication_steps += len(actual_steps)
        # Independently enumerate assignments, without using the generator's
        # path search or the now-removed selected-edge witness table.
        for d in range(256):
            assert any(mask & (1 << k) and
                       ((d >> u) & 1) == ((d >> v) & 1) == ((c >> k) & 1)
                       for k, (u, v) in enumerate(PAIRS))
    chunks = manifest["good_chunk_sizes"]
    assert sum(chunks) == 403 and all(1 <= n <= 32 for n in chunks)
    assert len([n for n in sources if n.startswith("CatalogueGood")]) == len(chunks)
    assert not re.search(r"\b(sorry|admit|native_decide|axiom)\b", combined)
    assert not re.search(r"\nlet j", combined), "Generated tactic block lost indentation"
    return {"numeric_payload_independently_checked": True, "format_version": 2,
            "good_rows": 403, "good_literal_statements_checked": len(literal_rows),
            "bad_rows": 7, "bad_fixed_assignment_checks": 1792,
            "edge_checked_implication_steps": implication_steps, "modules": len(sources),
            "compiled": False, "kernel_checked": False,
            "separate_kernel_evidence": "../verification/catalogue-split/results.json"}


def verify():
    start = time.perf_counter()
    catalogue = read("classification.json")
    graphs = catalogue["graphs"]
    certificates = read("compact-certificates.json")["graphs"]
    obstruction_list = read("obstruction-certificates.json")["obstructions"]
    obstructions = {o["id"]: o for o in obstruction_list}
    assert len(graphs) == len(certificates) == 410
    masks = [g["graph_mask"] for g in graphs]
    edges = [edge_set(mask) for mask in masks]
    assert len(set(masks)) == 410 and 0 in masks
    groups = defaultdict(list)
    for i, (graph, es) in enumerate(zip(graphs, edges)):
        assert decode_graph6(graph["graph6"]) == masks[i]
        assert frozenset(map(tuple, graph["edges"])) == es
        assert is_triangle_free(es)
        assert graph["edge_count"] == len(es)
        assert graph["degree_sequence"] == degree_sequence(es)
        assert graph["vertex_count"] == 8
        groups[(len(es), tuple(degree_sequence(es)))].append(i)
    nonisomorphism_pairs = 0
    for group in groups.values():
        for pos, i in enumerate(group):
            for j in group[pos + 1:]:
                nonisomorphism_pairs += 1
                assert independent_isomorphism(edges[i], edges[j]) is None
    closure = read("augmentation-closure.json")["records"]
    seen_transitions = set()
    for source, added, target, vertex_map in closure:
        assert 0 <= source < 410 and 0 <= target < 410 and 0 <= added < 28
        assert PAIRS[added] not in edges[source]
        augmented = edges[source] | {PAIRS[added]}
        assert is_triangle_free(augmented)
        assert (source, added) not in seen_transitions
        seen_transitions.add((source, added))
        assert relabel(augmented, vertex_map) == edges[target]
    required_transitions = {(i, k) for i, es in enumerate(edges) for k, e in enumerate(PAIRS) if e not in es and is_triangle_free(es | {e})}
    assert seen_transitions == required_transitions
    assert len(closure) == 3886
    # Completeness now follows by edge-addition induction; no search oracle used.
    patterns = deletion_assignments = 0
    for obstruction in obstruction_list:
        es = tuple(map(tuple, obstruction["edge_order"]))
        assert len(es) == len(set(es)) == 10 and is_triangle_free(es)
        assert degree_sequence(es) == obstruction["degree_sequence"]
        assert decode_graph6(obstruction["graph6"]) == mask_of(es)
        paths = obstruction["branch_paths"]
        branch = set(obstruction["branch_vertices"])
        interiors = [v for path in paths for v in path[1:-1]]
        assert len(interiors) == len(set(interiors)) and not branch.intersection(interiors)
        assert set(interiors) | branch == set(range(8))
        assert frozenset(tuple(sorted(e)) for path in paths for e in zip(path, path[1:])) == frozenset(es)
        if obstruction["id"] == "F1":
            assert sorted(len(path) - 1 for path in paths) == [2, 2, 3, 3]
            assert all(set((path[0], path[-1])) == branch for path in paths)
        else:
            expected_lengths = [1, 1, 2, 2, 2, 2] if obstruction["id"] == "F2" else [1, 1, 1, 1, 3, 3]
            assert sorted(len(path) - 1 for path in paths) == expected_lengths
            assert {frozenset((path[0], path[-1])) for path in paths} == {frozenset((u, v)) for u in branch for v in branch if u < v}
        actual_bad = [c for c in range(1024) if not any(satisfies(es, c, d) for d in range(256))]
        claimed_bad = [b["color_mask"] for b in obstruction["all_bad_colors"]]
        assert actual_bad == claimed_bad
        assert len(actual_bad) == obstruction["bad_color_count"]
        for bad in obstruction["all_bad_colors"]:
            c = bad["color_mask"]
            assert bad["colors"] == [(c >> k) & 1 for k in range(10)]
            check_implications(es, c, bad["unsat_certificate"])
            assert len(bad["clause_deletion_assignment_masks"]) == 10
            for removed, d in enumerate(bad["clause_deletion_assignment_masks"]):
                assert all(((d >> u) & 1) != ((c >> k) & 1) or ((d >> v) & 1) != ((c >> k) & 1) for k, (u, v) in enumerate(es) if k != removed)
            patterns += 1
        table = (HERE / obstruction["assignment_table"]["file"]).read_bytes()
        assert len(table) == obstruction["assignment_table"]["bytes"] == 5120
        assert hashlib.sha256(table).hexdigest() == obstruction["assignment_table"]["sha256"]
        assert sorted(row["removed_edge_index"] for row in obstruction["single_edge_deletions"]) == list(range(10))
        for row in obstruction["single_edge_deletions"]:
            removed = row["removed_edge_index"]
            subedges = es[:removed] + es[removed + 1:]
            assert tuple(map(tuple, row["remaining_edge_order"])) == subedges
            assert len(monochromatic_edges(subedges, row["side_mask"])) <= 1
            offset = row["assignment_table_offset_bytes"]
            assert row["assignment_table_length_bytes"] == 512
            for c in range(512):
                assert satisfies(subedges, c, table[offset + c])
                deletion_assignments += 1
    assert patterns == 16 and deletion_assignments == 15360
    side_count = bad_count = 0
    bipartization_counts = Counter()
    minimal_ids_seen = set()
    for graph, es, certificate in zip(graphs, edges, certificates):
        assert graph["graph6"] == certificate["graph6"]
        bipartization = min(len(monochromatic_edges(es, s)) for s in range(256))
        assert bipartization == graph["minimum_edges_to_delete_for_bipartiteness"]
        bipartization_counts[bipartization] += 1
        if certificate["kind"] == "near_bipartite":
            assert graph["adaptable"]
            assert bipartization <= 1
            exceptions = monochromatic_edges(es, certificate["side_mask"])
            assert len(exceptions) <= 1
            assert frozenset(exceptions) == frozenset(map(tuple, certificate["exceptional_edges"]))
            # All colorings are satisfied by the single flip-side rule.
            side_count += 1
        else:
            assert not graph["adaptable"] and bipartization == 2
            assert certificate["embeddings"]
            for embedding in certificate["embeddings"]:
                obstruction = obstructions[embedding["obstruction_id"]]
                image = relabel(frozenset(map(tuple, obstruction["edge_order"])), embedding["vertex_map"])
                assert image <= es
                if len(es) == 10:
                    minimal_ids_seen.add(embedding["obstruction_id"])
            bad_count += 1
    assert (side_count, bad_count) == (403, 7)
    assert minimal_ids_seen == {"F1", "F2", "F3"}
    # Every deletion of a minimal graph was certified adaptable. Every other
    # bad representative strictly contains one, which proves graph minimality.
    all_bad = [g for g in graphs if not g["adaptable"]]
    assert Counter(g["edge_count"] for g in all_bad) == {10: 3, 11: 2, 12: 2}
    assert sum(g["edge_count"] <= 9 for g in graphs) == 266
    # Independent, optional downloaded catalogue cross-check.
    raw = (HERE / "data/graph8.g6").read_text(encoding="ascii").splitlines()
    assert len(raw) == 12346
    filtered = [edge_set(decode_graph6(line)) for line in raw]
    filtered = [es for es in filtered if is_triangle_free(es)]
    assert len(filtered) == 410
    targets = set()
    for es in filtered:
        group = groups[(len(es), tuple(degree_sequence(es)))]
        matches = [j for j in group if independent_isomorphism(es, edges[j]) is not None]
        assert len(matches) == 1
        targets.add(matches[0])
    assert len(targets) == 410
    sparse_m8 = read("m8-deletion-analysis.json")
    m8_edges = tuple(map(tuple, sparse_m8["original_M8_edge_order"]))
    assert len(sparse_m8["nonadaptable_ten_edge_deletions"]) == 6
    observed_types = Counter()
    for row in sparse_m8["nonadaptable_ten_edge_deletions"]:
        kept = [m8_edges[k] for k in row["remaining_original_edge_indices"]]
        assert set(row["removed_original_edge_indices"]) | set(row["remaining_original_edge_indices"]) == set(range(12))
        obstruction = obstructions[row["obstruction_id"]]
        assert relabel(frozenset(map(tuple, obstruction["edge_order"])), row["embedding_from_canonical_obstruction"]) == frozenset(kept)
        actual_bad = [c for c in range(1024) if not any(satisfies(kept, c, d) for d in range(256))]
        assert actual_bad == row["bad_color_masks_in_remaining_edge_order"]
        observed_types[row["obstruction_id"]] += 1
    assert observed_types == {"F2": 2, "F3": 4}
    lean_payload = verify_lean_payload(graphs, certificates)
    result = {
        "status": "passed",
        "python_executable": sys.executable,
        "python_version": sys.version,
        "independent_of_generator_imports": True,
        "graph_generation_completeness_verified_by": "empty eight-vertex graph plus all 3886 triangle-free edge-addition closure isomorphisms",
        "nonisomorphism_pair_checks_after_degree_pruning": nonisomorphism_pairs,
        "trianglefree_isomorphism_classes": 410,
        "constructive_good_certificates": side_count,
        "embedded_bad_certificates": bad_count,
        "bad_patterns_of_minimal_obstructions_exhausted": patterns,
        "deletion_assignment_table_entries_checked": deletion_assignments,
        "bipartization_number_histogram": dict(sorted(bipartization_counts.items())),
        "catalogue_independent_crosscheck": True,
        "M8_sparse_deletion_type_counts": dict(observed_types),
        "Lean_processes_started": 0,
        "generated_Lean_payload": lean_payload,
        "elapsed_seconds": time.perf_counter() - start,
    }
    (HERE / "verification.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    verify()
