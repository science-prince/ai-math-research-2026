# Proposed period-120 phase-witness prefilter (research; no new Lean coverage)

The exact cubic leaf's paper bound q < 421875000 leaves 17,578,124 q-grid slots, 25 through 421874977 in steps of 24. The full finite interval has been covered by dual external computations. The presently checked Lean finite sample remains the first 64 slots, not this pilot.

## Local deletion certificate

Suppose e = m mod 120, and set P = 120h, where h is 1, 2 or 3 in the initial design. For a candidate base q and a fixed auxiliary modulus ell >= 2, it is enough to verify:
1. q^P mod ell = 1;
2. for every j<h, q^(e+120j)-q mod ell is not in the image of z -> z^3-z on Z/ell Z.

Indeed m mod (120h) is e+120*((m/120) mod h), and raising q to a multiple of P is congruent to 1. Any solution to p^3-p=q^m-q would make this residue part of the image. No order minimality, primality test for ell, or reliance on ell-1 is needed in this deletion lemma. When q mod ell is zero, the first premise cannot hold and a tautology is never deleted. It is sufficient to store witnessed failures; every omitted or passing entry may be kept. This gives a conservative certificate even with incomplete tables.

For implementation, precompute sparse rejected q residues a<ell at each e and h. For a rejected row, the checker needs one q^P modular equality and at most three image-membership failures. The existing Lean modular-image table and power-reflection code can be reused, as can the exact residue lift Nat.mod_mul. Convert each rejection table to a bitmask, map residue a to grid phase q0+24j modulo ell, repeat and truncate it, then subtract the bitwise OR of all rejection masks from the exact e mask after the already checked period-120 prefix. If any m is admissible, its covered bit passes all such rejection checks, so it persists into the existing suffix DFS. Composite witnesses can remain a separate checked mask; they need not be rediscovered for every exponent row.

## Bounded duplicate engineering evidence

The fixed benchmark uses exactly the 139 auxiliary primes generated from the previously archived period sequence ending at 6983776800. Two 1024-slot slices, starting at q=25 and q=421850425 (ending at the actual q cap), were tested with Node in under one second. Both are inside the previously covered range. The ordinary global even-mod prefilter retained 166 / 86 prime bases. The fixed period-120 prefix retained 724 / 340 base–exponent pairs before advanced projection.

- With h=1, 90 / 17 pairs at 33 / 9 bases remain.
- With h<=2, 64 / 14 pairs at 30 / 7 bases remain.
- With h<=3, 50 / 12 pairs at 28 / 6 bases remain. These exactly agree with unrestricted per-prime projection on both pilots, but that equality is not assumed for full stock verification.
- The rejected pairs can all be represented by at most 728 / 335 direct failure checks on the two pilots. Phase witnesses cut the prefix candidate-pair counts by 14.48x / 28.33x. This does not itself certify the untested base slots.

An alternative cluster/CRT projection is logically valid: gather all constraints with a chosen prime coordinate, intersect the corresponding residue classes in their local lcm, then existentially eliminate that coordinate. The remaining constraints do not touch it, so the equivalence follows from CRT. The full 139-stage pilot's first group join exceeded the 50000 cutoff on every tested base surviving the standard global prefilter; a naïve all-constraint join is therefore not the recommended next branch. Adaptive grouped local periods preserved the exact projection of every fixed-stage state but gave only modest work reduction in the eight-stage backup pilot.

## Next strict validation

Start with a standalone lemma over the original kernel, check a very small exact witness table with rfl/decide +kernel, then check equivalence of its repeated residue bitmaps against independent entrywise generation. Only after these pass should this be integrated with cachedBlock and replayed on the already known first 64, then a moderately larger block. No new runner attempt while even a trivial original Lean command times out. The nearest finite proof blocker is the exact kernel replay of the entire q range, not the soundness of dual external completion.

The supplied scripts are design experiments and their raw stdout. Do not describe this as a new coverage or accepted theorem.

## Exact table catalogue and practical size plan

The bounded catalogue enumeration over the published 139 auxiliary moduli is not a sweep over the q interval. For each l and residue a, it checks a^(120h)=1, h=1,2,3 and the local cubic image for all 40 prefix residues e. It emits only the first valid rejecting h per (l,a,e). There are 196,139 residue positions across the 139 moduli, 7,796 nonzero (l,a) with some eligible h, 130 moduli having a rejection, and 5,026 nonempty per-(l,e) masks. Exact first-h counts are 50,344 + 5,516 + 3,392 = 59,252 witnessed deletions. There are 71,552 individual failed local-image checks if each witness is checked by its shortest h. The individual power computations can be shared for the same (l,a,h), regardless of e. Dense mask bits total 7,845,560 (~0.981 MB); alternatives are sparse low-order residue rows or grouping equal bitsets. The catalogue directly rechecks each discovered row with independent residue powering. It is not a Lean certificate yet.

The q grid has exactly 17,578,124 slots. Width 1024 would require 17,167 partial or full blocks; width 4096 needs 4,292; width 65,536 needs 269. The practical starting strategy is revalidate fixed slices of width 64/256, then choose larger widths only from measured strict throughput. Combine local veto words by bitwise OR with the existing early prime and exact e masks; avoid scanning bits individually unless they survive. Reuse one certified (l,a,h) power across all e and reduce local q arithmetic to the residue provenance. The two 1024 pilots leave 0.0488 and 0.0117 exponent pairs per grid slot; these are engineering estimates, not a global bound. No predicted total kernel runtime is asserted.

Tool output from the pool comparison on the same two already-covered pilots: 9 implicated primes leave 206/99 pairs, 16 leave 184/75, all 31 with l≤197 leave 197/62, and all 139 leave 50/12. An ordered two-tier prefilter can use the small pool first to save repeated mask intersections, but the full catalogue still materially strengthens rejection. Favor exact sparse rejection validation plus existing suffix for the proof; experiment with ordering after a strict check.

The checker draft PhaseWitness750-DRAFT.lean is written against the exact publicly archived passAt_reduce, bitPassAt_true_iff, and Nat.mod_mul versions. It deliberately leaves the pre-existing periodic mask/hybrid integration for the next actual runner. No unverified kernel output is claimed.
