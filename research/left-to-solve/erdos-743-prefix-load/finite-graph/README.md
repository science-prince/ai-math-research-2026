# A checked finite-graph interface for the load-capped prefix

This addendum changes the **input and output interface**, not the
numerical threshold. Both earlier archives are unchanged. The proofs
are in Lean 4.33.1 (Init only) and do not rely on the Python examples.

## The statement now takes adjacency relations

For a family `T : (k : Nat) → Fin k → Fin k → Prop`, take m ≥ 2 and
n satisfying

    max(0,10m−n−2)² ≤ 66m²,  equivalently  n ≥ ⌈(10−√66)m⌉−2.

For each k=2,…,m impose either of the following equivalent graph tests.
There are no compatibility assumptions between different orders.

1. `TreeTest`: symmetric and loopless, all vertices mutually reachable
   by finite walks, and exactly k−1 unordered edges. The count comes
   from the relation itself, not a supplied list or certificate.
2. `BridgeTest`: positive order, symmetric, all vertices mutually
   reachable, and for each adjacent i,j the endpoints are no longer
   mutually reachable after deleting the unordered pair {i,j}. No
   edge-count hypothesis. A loop would violate the deletion test,
   since the empty walk survives. At k=0 the positive-order field
   prevents vacuous satisfaction; at k=1 the unique valid relation
   is empty.

`Prefix62.graph_prefix` and `Prefix62.bridge_prefix` respectively yield
`FinPacking T m n`. This gives a *single* family of maps

    F : (i : {k : Nat // 2 ≤ k ∧ k ≤ m}) → Fin i.val → Fin n

with each Fᵢ injective. If i<j, no image edge of Tᵢ occurs in the image
of Tⱼ, **in either orientation**. For each x : Fin n, every list of
distinct neighbours of x in the image union has length ≤ m−1. The
conclusion mentions no internal tree construction, host label list,
or construction ordering. The semantic threshold in real numbers is
just a reading of the natural-number inequality used by Lean.

## Equivalences, proved in both directions

All named results below are in namespace `Prefix62` and quantify over
any k and any relation A on Fin k.

- `ordinary_iff` (FinEquiv62.lean): `Ordinary A ↔ ∃ p, Represents A p`.
  Ordinary means symmetry, an edge directed across every nontrivial
  cut, and a cover of the unordered adjacencies by fewer than k pairs.
- `tree_iff` (Reach62.lean): `TreeTest A ↔ ∃ p, Represents A p`.
- `bridge_iff_tree` and `bridge_iff_rep` (FinBridges62.lean):
  `BridgeTest A ↔ TreeTest A` and, explicitly,
  `BridgeTest A ↔ ∃ p, Represents A p`.

Here p is a `Piece` carrying the base archive's inductive `Built` proof.
`Represents` requires length k, all labels < k, *every* Fin k label
present, and exact equivalence on all ordered adjacencies. Hence these
are equivalences of complete labelled graphs, not merely embeddings of
some spanning subgraph. No leaf insertion order is an input.

### Proof route

* Grow a spanning tree one crossing edge at a time. When fewer than k
  vertices have been taken, a missing label exists by cardinality. At
  k labels the distinctness and bounds force full coverage.
* For a graph with at most k−1 unordered edges, the k−1 spanning edges
  saturate the cover. An extra edge would give k distinct endpoint
  tokens in a shorter list. Conversely a predicate constant on all
  built edges is constant on the vertex list, giving the cut property.
* `inventory` traverses every ordered pair, retains adjacent pairs and
  deduplicates (min,max) tokens. `Represents.exact_inventory` proves
  token membership in both directions, and `Represents.exact_count`
  transfers the exact count by distinctness. `Reach` is the inductive
  closure under walk extension; cut connectivity and walk connectivity
  are interderived. In particular `reach_prefix` only requires symmetry,
  reachability and a count **less than** k.
* If deleting an edge still allows a walk between its endpoints, any
  walk can be rerouted using that walk or its reverse. The connected
  graph left over has strictly fewer edges, contradicting the count
  already proved for a connected graph with at most k−1 edges.
  Conversely, for an all-bridges graph, grow the spanning tree without
  a sparsity hypothesis. Any missing graph edge would have a bypass
  inside that tree.
* `encode` constructs the whole decreasing schedule. `recover` extracts
  one coherent map table from the inductive packing, retaining coverage
  as well as separation. `union_iff` proves exact agreement of the
  ordered image union with the output adjacency list when the initial
  edge set is empty. `Table.to_fin` transports the labels into Fin n,
  proves injectivity and both orientation exclusions, and translates
  the degree cap to arbitrary distinct neighbour lists.

## Independent checks

The mathematical sanity checks run by `examples.py` compare
four tests: cut connectivity with the edge bound, walk connectivity
and exact count, disconnection after deleting each edge, and successful
leaf removal followed by reconstruction of the entire adjacency matrix.
The examples include every symmetric relation through order five with
loops allowed, and every loopless symmetric relation of order six.
They also construct simultaneous images for every labelled input family
of orders 2 through m for m=2,3,4,5. These finite checks are **not** a
premise of the Lean results.

## Replay from source

Default relative paths from the directory holding this README:

- `../Erdos743-prefix-load.zip`:
  `122ab0e7fb945b8d1631258eba40dbc9b498fc5a62bcb1263c39b7f0a1cf0355`
- `../linear-deficit/Erdos743-linear-deficit.zip`:
  `bb65ac16b1c2ec35f96168e80ff19f7f1cce885df2ebdba5b8d0e6b80a3883aa`

Use Python 3.10+ and the Lean 4.33.1 distribution with both `lean` and
`leanchecker` on PATH. Unpack this supplement into `finite-graph/` beside
the linear-deficit directory. From inside finite-graph run:

    sha256sum -c SHA256SUMS
    python3 -I -B replay.py

Or pass `--base BASE_ZIP --gain LINEAR_ZIP`. The script pins both
dependency archives by SHA-256, copies only the required source files
into a new empty directory, rebuilds 8+3+8 modules under strict flags,
checks axiom reports, and runs leanchecker on each module. Neither
prior script files nor pre-built project binaries are executed. See
replay.log for the reference run; timings vary.

## What this does not establish

The standard graph tests are now connected to the packing theorem
**in Lean**, but these are our own definitions on relations, not
Mathlib's `SimpleGraph.IsTree`, `SimpleGraph.map` or `edgeSet`. No
Mathlib comparison, registered leaf or official checker run is claimed.
The host is larger than m in general. The earlier conditional tail
argument remains conditional, and there is no claim of a full solution
or priority.

