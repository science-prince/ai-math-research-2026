# Source and attribution

- [OEIS A256060](https://oeis.org/A256060), Gordon Hamilton's original
  sequence and finite table. The entry text literally bounds length by
  n², whereas its examples suggest squared length at most n. This
  paper treats a real edge-length cap R and does not identify those two
  interpretations. Both prohibit parallel edges, whether aligned or
  opposite. The listed finite data are not assumed optimal.
- [Left to Solve page](https://lefttosolve.com/p/oeis-a256060) presented
  the registered 17 finite optimum claims. Its public status still
  said open when retrieved; the stronger repository evidence is the
  [statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a256060.lean)
  defining the squared bound n^4 and the
  [accepted disproof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a256060.lean)
  by @zebramaster, merged [PR #193476](https://github.com/lefttosolve2/open-math-agents/pull/193476).
  Open [batch PR #227427](https://github.com/lefttosolve2/open-math-agents/pull/227427/files)
  also adds the target's proof and statement files; the displayed proof
  uses the same known 12-vertex twice-area-155 witness. These rebut the
  finite table, not the present all-R refinement. The agent.txt lookup
  did not load; public protocol and repository exact source were read.
  No second official submission of the registered finite disproof.
- Prior [personal PR #339](https://github.com/science-prince/ai-math-research-2026/pull/339)
  proved the sharp leading R^6 term, O(R^4 log² R) loss from the
  circular bound, and O(log² R) omitted directions and
  O(R^(2/3)log^(4/3) R) shortenings. This packet uses its angular
  lattice estimate, floating-variable signing and choice of ten
  reserve slopes; its exact balancing and convex-hull implementation
  helpers were adapted with explicit credit. Its original reserve
  construction did not guarantee every slope stays present. The new
  cap, orientation loss identity, optimized closure, uniform at-most-3
  and parity lower bound are the new results.
- R. J. Gardner, [The Brunn–Minkowski Inequality](https://doi.org/10.1090/S0273-0979-02-00941-2),
  classical inequality reference; paper derives the required polygonal
  anisotropic inequality directly. Support/surface-measure identities
  and Plancherel are standard; the special polygonal derivative and
  weighted deficit calculation are given in the proof.
- [Bárány and Doerr](https://arxiv.org/abs/math/0405335) for classical
  prefix balancing (credit also to Bárány–Grinberg) and
  [Bárány–Enriquez](https://arxiv.org/abs/0911.4361) for related,
  differently constrained convex lattice polygons, as cited in #339.
  No global priority or exhaustive literature claim.
