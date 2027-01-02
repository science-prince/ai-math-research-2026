# Independent replay of literal strong-core certificates

This is an independent check of a **sample**, not a substitute for replaying
all the [checked stripes](STRONG_NINE_ROUTE.md). The 21 sampled strong order-nine
cores span all four minimum-semidegree strata. Some are controls outside the two
strata needed for order twelve, and sample successes are not added to the
contiguous coverage tally.

## What the verifier sees

The supplier gives just a core orientation and literal triples for each
15-triangle packing, together with test-mask pairs and the rectangle count. It
does not supply the production solver's leave description, matching table,
matching split, free profiles, or edge-disjointness proof. The Python replay
reconstructs these from the triples:

1. Each old triple is transitive and all 45 used edges are distinct. The ten
   unused edges really form a 2-factor on ten active vertices.
2. A triangle using just one attachment reduces to excluding exactly one of
   the four bit pairs on an old arc. Direct products of the other three pairs
   generate all eligible masks; the two edges of a pair of roots in a common
   triangle must agree at its old pivot. Marginal groups are rebuilt from the
   complement's literal spoke set.
3. Every rectangle is checked with the [two-path transversal characterization](ROBUST_PATH_TRANSVERSAL.md),
   on the literal oriented leave. If the attachment edge belongs to the leave,
   check both of its orientations. For a used attachment edge the pivot agreement
   test already makes the triangle transitive in either direction.
4. The seed pair must lie in a newly covering forward rectangle, and the union
   of all accepted rectangles and their swaps must cover all 131,328 unordered
   first-two-root masks. A literal 3-matching for any third-root mask follows
   from the verified path-hitting theorem for degree-two leaves.

The production solver searches for witnesses; this verifier only proves what
its literal packings certify. This is independent of the production rectangle
construction and the production orientation truth table, not an independent
search for the same witnesses.

## Reproduction and exact scope

Run:

    node generate_literal_trace.js > all-traces.jsonl
    python3 replay_literal.py all-traces.jsonl

The supplier uses original production source blob
`c31d1b5962904dd6f99ca34b042179baa31be37d` and its default geometry order;
individual full-stripe searches may use different geometry orders without
changing the core enumeration. `sample-s1-index0.json` is a standalone
literal fixture also accepted by `python3 replay_literal.py sample-s1-index0.json`.
The concatenated trace SHA-256 was
`3d416cd4233beb4d65f9c5316ede2c2d9175730d665201bf05a10d7614ec0800`.
The full sample replay checked 3,007 packings, 79,452 potential profiles
(53,246 accepted rectangles), and 2,757,888 unordered root-mask pairs; actual
exit zero. This is not a kernel formalization or the final order-12 result.
