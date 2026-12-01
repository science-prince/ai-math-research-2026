"""Reproduce the constructive certificates in report.md; standard library only.

Run with D:/Anaconda3/envs/selfcontrol/python.exe. No Lean, network, or H(n)
computation. All output files are written next to this script.
"""

from collections import Counter, defaultdict, deque
from itertools import combinations, product
from pathlib import Path
import json
import random


def incidence(clauses):
    inc = defaultdict(list)
    for i, clause in enumerate(clauses):
        for x in clause:
            inc[x].append(i)
    return inc


def components(clauses):
    """Return clause indices for each nonempty incidence component."""
    inc = incidence(clauses)
    unseen = set(range(len(clauses)))
    result = []
    while unseen:
        todo = [min(unseen)]
        unseen.remove(todo[0])
        comp = []
        while todo:
            i = todo.pop()
            comp.append(i)
            for x in clauses[i]:
                for j in inc[x]:
                    if j in unseen:
                        unseen.remove(j)
                        todo.append(j)
        result.append(sorted(comp))
    return result


def proper(clauses, coloring):
    return all(len({coloring[x] for x in c}) == 2 for c in clauses)


def hall_coloring(clauses):
    """Construct the strict-Hall coloring, refusing an unreachable matched core.

    The proof explains why refusal cannot happen for a connected, nonregular
    3-uniform hypergraph of maximum degree three.
    """
    clauses = [tuple(sorted(c)) for c in clauses]
    inc = incidence(clauses)
    owner = {}

    def augment(i, visited):
        for x in clauses[i]:
            if x in visited:
                continue
            visited.add(x)
            if x not in owner or augment(owner[x], visited):
                owner[x] = i
                return True
        return False

    for i in range(len(clauses)):
        assert augment(i, set()), "Hall matching does not exist"
    representative = {i: x for x, i in owner.items()}
    reverse = defaultdict(list)
    for i, c in enumerate(clauses):
        x = representative[i]
        for y in c:
            if y != x:
                reverse[y].append(x)
    distance = {x: 0 for x in inc if x not in owner}
    queue = deque(sorted(distance))
    while queue:
        y = queue.popleft()
        for x in reverse[y]:
            if x not in distance:
                distance[x] = distance[y] + 1
                queue.append(x)
    assert len(distance) == len(inc), "closed regular/unreachable core remains"
    coloring = {}
    witnesses = {}
    for x in sorted(inc, key=lambda x: (distance[x], x)):
        if distance[x] == 0:
            coloring[x] = 0
        else:
            c = clauses[owner[x]]
            y = next(y for y in c if distance[y] == distance[x] - 1)
            coloring[x] = 1 - coloring[y]
            witnesses[x] = y
    assert proper(clauses, coloring)
    return coloring, {
        "representatives": {str(i): x for i, x in representative.items()},
        "free_variables": sorted(set(inc) - set(owner)),
        "distance": {str(x): d for x, d in distance.items()},
        "opposite_witness": {str(x): y for x, y in witnesses.items()},
    }


def boundary_coloring(clauses):
    out = {}
    certificates = []
    for ids in components(clauses):
        sub = [clauses[i] for i in ids]
        degrees = [len(v) for v in incidence(sub).values()]
        assert max(degrees) <= 3 and min(degrees) < 3
        col, certificate = hall_coloring(sub)
        out.update(col)
        certificates.append(certificate)
    assert proper(clauses, out)
    return out, certificates


def graph_data(n, edges):
    edges = sorted({tuple(sorted(e)) for e in edges})
    assert all(0 <= u < v < n for u, v in edges)
    edge_id = {e: i for i, e in enumerate(edges)}
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    triangles = []
    for u, v in edges:
        for w in sorted(adj[u] & adj[v]):
            if v < w:
                triangles.append((u, v, w))
    clauses = [tuple(sorted(edge_id[e] for e in combinations(t, 2)))
               for t in triangles]
    k4free = all(not (adj[w] & (adj[u] & adj[v]))
                 for u, v in edges for w in (adj[u] & adj[v]))
    return edges, edge_id, adj, triangles, clauses, k4free


def near_bipartite_link(vertices, edges):
    """One bipartizing edge allowed in each ORIGINAL connected component."""
    vertices = set(vertices)
    adj = {x: set() for x in vertices}
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    unseen = set(vertices)
    result = []
    while unseen:
        root = min(unseen)
        comp, todo = set(), [root]
        unseen.remove(root)
        while todo:
            x = todo.pop()
            comp.add(x)
            for y in adj[x]:
                if y in unseen:
                    unseen.remove(y)
                    todo.append(y)
        ce = sorted((x, y) for x in comp for y in adj[x] if x < y)
        chosen = None
        for omitted in [None] + ce:
            side = {}
            ok = True
            for start in sorted(comp):
                if start in side:
                    continue
                side[start] = 0
                queue = deque([start])
                while queue and ok:
                    x = queue.popleft()
                    for y in sorted(adj[x]):
                        if tuple(sorted((x, y))) == omitted:
                            continue
                        if y not in side:
                            side[y] = 1 - side[x]
                            queue.append(y)
                        elif side[y] == side[x]:
                            ok = False
                            break
                if not ok:
                    break
            if ok:
                chosen = {"side": side, "exception": omitted}
                break
        if chosen is None:
            return None
        result.append(chosen)
    return result


def graph_certificate(n, graph_edges):
    edges, edge_id, adj, triangles, clauses, k4free = graph_data(n, graph_edges)
    assert k4free
    inc = incidence(clauses)
    assert max((len(v) for v in inc.values()), default=0) <= 3
    coloring = {i: 0 for i in range(len(edges))}
    methods = Counter()
    component_data = []
    for ids in components(clauses):
        sub = [clauses[i] for i in ids]
        ci = incidence(sub)
        ce = set(ci)
        regular = all(len(v) == 3 for v in ci.values())
        if not regular:
            col, witness = hall_coloring(sub)
            methods["boundary"] += 1
            detail = {"method": "boundary", "hall": witness}
        else:
            found = None
            for v in sorted({x for e in ce for x in edges[e]}):
                neighbors = {y if x == v else x for e in ce
                             for x, y in [edges[e]] if v in (x, y)}
                link = [edges[e] for e in ce
                        if all(x in neighbors for x in edges[e])]
                certificate = near_bipartite_link(neighbors, link)
                if certificate is not None:
                    found = (v, neighbors, certificate)
                    break
            assert found is not None, "regular component lacks a link certificate"
            v, neighbors, link_certificate = found
            retained = [clauses[i] for i in ids if v not in triangles[i]]
            col, hall_witness = boundary_coloring(retained)
            # Retained graph edges can have zero remaining triangle degree.
            col.update({e: 0 for e in ce if v not in edges[e] and e not in col})
            for certificate in link_certificate:
                side = certificate["side"]
                exception = certificate["exception"]
                flip = 0
                if exception is not None:
                    a, b = exception
                    if side[a] == side[b] == col[edge_id[tuple(sorted((a, b)))]]:
                        flip = 1
                for x, s in side.items():
                    col[edge_id[tuple(sorted((v, x)))]] = s ^ flip
            assert proper(sub, col)
            methods["regular_with_link"] += 1
            detail = {"method": "regular_with_link", "pivot": v,
                      "link": link_certificate, "residual_hall": hall_witness}
        coloring.update(col)
        detail.update({"variables": len(ci), "triangles": len(ids),
                       "degree_histogram": dict(Counter(map(len, ci.values())))})
        component_data.append(detail)
    assert proper(clauses, coloring)
    # Red spanning graph is triangle-free and contains every triangle-free edge.
    assert all(any(coloring[e] == 0 for e in c) for c in clauses)
    assert all(any(coloring[e] == 1 for e in c) for c in clauses)
    assert all(coloring[e] == 0 for e in range(len(edges)) if e not in inc)
    return {
        "n": n, "edges": len(edges), "triangles": len(triangles),
        "degree_histogram": dict(Counter(map(len, adj))),
        "edge_triangle_degree_histogram": dict(Counter(len(inc.get(e, []))
                                                       for e in range(len(edges)))),
        "k4free": k4free, "methods": dict(methods),
        "components": component_data,
        "edge_coloring": [[u, v, coloring[i]] for i, (u, v) in enumerate(edges)],
    }


def independent_blowup(n, edges, weights):
    assert len(weights) == n and all(x >= 1 for x in weights)
    modules = []
    next_vertex = 0
    for weight in weights:
        modules.append(list(range(next_vertex, next_vertex + weight)))
        next_vertex += weight
    return next_vertex, [(x, y) for u, v in edges
                         for x in modules[u] for y in modules[v]]


def petersen():
    return sorted({tuple(sorted(e)) for i in range(5)
                   for e in [(i, (i + 1) % 5), (i, i + 5),
                             (i + 5, (i + 2) % 5 + 5)]})


def line_graph(edges):
    return len(edges), [(i, j) for i, j in combinations(range(len(edges)), 2)
                        if set(edges[i]) & set(edges[j])]


def abstract_checks():
    # Exhaust ALL 3-uniform hypergraphs on at most five labeled variables.
    checked, components_checked = 0, 0
    for n in range(3, 6):
        possible = list(combinations(range(n), 3))
        for mask in range(1 << len(possible)):
            clauses = [c for i, c in enumerate(possible) if mask >> i & 1]
            if any(len(v) > 3 for v in incidence(clauses).values()):
                continue
            for ids in components(clauses):
                sub = [clauses[i] for i in ids]
                if min(map(len, incidence(sub).values())) < 3:
                    col, _ = hall_coloring(sub)
                    assert proper(sub, col)
                    components_checked += 1
            checked += 1
    # Supplement with reproducibly sampled larger subcubic incidence systems.
    rng = random.Random(15120261130)
    sampled_components = 0
    for _ in range(400):
        n = rng.randrange(6, 40)
        degrees = Counter()
        clauses = set()
        for _ in range(6 * n):
            c = tuple(sorted(rng.sample(range(n), 3)))
            if c not in clauses and all(degrees[x] < 3 for x in c):
                clauses.add(c)
                degrees.update(c)
        clauses = sorted(clauses)
        for ids in components(clauses):
            sub = [clauses[i] for i in ids]
            if min(map(len, incidence(sub).values())) < 3:
                hall_coloring(sub)
                sampled_components += 1
    fano = [c for c in combinations(range(7), 3)
            if (c[0] + 1) ^ (c[1] + 1) ^ (c[2] + 1) == 0]
    fano_colorings = [bits for bits in product(range(2), repeat=7)
                      if proper(fano, dict(enumerate(bits)))]
    assert not fano_colorings
    minus_line = [c for c in fano if c != (0, 1, 2)]
    good = [bits for bits in product(range(2), repeat=7)
            if proper(minus_line, dict(enumerate(bits)))]
    assert good and all(bits[0] == bits[1] == bits[2] for bits in good)
    hall_coloring(minus_line)
    return {"small_subcubic_hypergraphs_checked": checked,
            "small_nonregular_components_checked": components_checked,
            "sampled_nonregular_components_checked": sampled_components,
            "fano_edges": fano, "fano_proper_colorings": len(fano_colorings),
            "fano_minus_line_proper_colorings": len(good),
            "fano_minus_line_boundary_forced_equal": True}


def main():
    output = {"abstract_checks": abstract_checks(), "graphs": {}}
    book_edges = [(0, 1)] + [(x, y) for x in (0, 1) for y in (2, 3, 4)]
    output["graphs"]["three_page_book"] = graph_certificate(5, book_edges)
    n, e = independent_blowup(3, [(0, 1), (1, 2), (0, 2)], [3, 3, 3])
    output["graphs"]["K333"] = graph_certificate(n, e)
    cyclic = {(7 * p + i, 7 * ((p + 1) % 3) + (i + d) % 7)
              for p in range(3) for i in range(7) for d in range(4)}
    output["graphs"]["cyclic_21_8regular"] = graph_certificate(21, cyclic)
    p = petersen()
    ln, le = line_graph(p)
    n, e = independent_blowup(ln, le, [3] * ln)
    output["graphs"]["triple_blowup_line_petersen"] = graph_certificate(n, e)
    # Check the independent-blowup transfer beyond edge triangle degree three.
    n, e = independent_blowup(ln, le, [4] * ln)
    base = graph_certificate(ln, le)
    base_colors = {(u, v): c for u, v, c in base["edge_coloring"]}
    ee, _, adj, _, cc, k4free = graph_data(n, e)
    coloring = {i: base_colors[tuple(sorted((u // 4, v // 4)))]
                for i, (u, v) in enumerate(ee)}
    assert k4free and proper(cc, coloring)
    output["blowup_transfer_degree4"] = {
        "n": n, "edges": len(ee), "triangles": len(cc),
        "vertex_degrees": sorted(set(map(len, adj))),
        "edge_triangle_degrees": sorted(set(map(len, incidence(cc).values()))),
        "k4free": k4free, "valid_pulled_back_coloring": True,
    }
    result_path = Path(__file__).resolve().with_name("certificates.json")
    result_path.write_text(json.dumps(output, indent=2, ensure_ascii=False),
                           encoding="utf-8")
    print(json.dumps({
        "abstract_checks": output["abstract_checks"],
        "graph_summaries": {name: {k: v for k, v in data.items()
                                   if k not in ("components", "edge_coloring")}
                            for name, data in output["graphs"].items()},
        "blowup_transfer_degree4": output["blowup_transfer_degree4"],
        "certificate_file": str(result_path),
    }, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
