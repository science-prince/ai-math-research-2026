# Finite all-pairs strengthening: Fibonacci totients on [301,601]

**Result.** For the 301 indices 301 through 601, all 45,150 unordered pairs are separated by exact rational Euler-product bounds. This includes every check of the registered adjacent H1 but also every nonadjacent pair in the same block. No claim for other indices or the full infinite problem. Prior personal Python computation already covered this numeric range as part of a much larger bounded calculation; the new artifact is the Lean rank-permutation certificate and its explicit argument, not discovery of the finite numerical fact.

**Core proof.** Check that the proposed strict rank order is a permutation by sorting with transparent insertion sort, certifying the literal sorted list by the kernel, and composing with the general permutation theorem. Check the 300 strict neighboring cross-products in twelve independently kernel-checked 25-edge shards. The bounds are interpreted by the general theorem `FibTotientAllPairs301to601.block_pairwise_distinct`: any value sequence satisfying the certified integer interval bounds is injective on the block, because each neighbor is strictly ordered and transitivity completes the other pairs. The source offers a full Mathlib/official-target adapter in a separate candidate; the core proof is not a run of that adapter.

Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6), `lean --trust=0 -DwarningAsError=true -j1 --stdin`. Strict import-minimal source, 14,026 bytes at SHA-256 7d137bc9f1e64d22a0703adf88fc93a53659e886be7cff2c06cfd25f04a841a1:
'FibTotientAllPairs301to601.block_pairwise_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
exit 0 wall_s 42.280716099005076 peak_rss_kib 1656020

**Independent Python audit.** Recompute every Fibonacci number by binary doubling, enumerate primes by Eratosthenes, peel all powers of primes below 15,000, and test all unordered pairs directly with exact Fraction arithmetic, without using the order as proof. The program also constructs the lower-cost 300-edge asymmetric schedule. Measured command exit 0.
full exact intervals: independently checked all 45150 unordered pairs; rank inversion count 109 max index displacement 2
edge schedule full sum 87140 hard cases [(249, 550, 552, 750, 15000)]
rank order SHA c2db098b4fd5810ee4e1d40be12cc223161161e4d7dfa30d3d309e9658eb8f71

It is not the original index order: there are 109 inversions and no value shifts by more than two ranks. A uniform cutoff of 5,000 leaves exactly one sorted-neighbor overlap, between F_550 and F_552. That comparison separates strictly with cutoff 750 for the upper bound at n=550 and 15,000 for the lower bound at n=552. Every fundamental factor bound follows the standard Euler product proof: after stripping all powers of p<B, a remaining B-rough cofactor r<B^(k+1) has at most k distinct prime factors; each contributes at least (B−1)/B and at most 1. All numerical claims above are bounded.

**Exact stock alternative.** The 28,567-byte candidate keeps the exact registered `OMA.solution` and exact parent, and also declares a theorem for the strictly stronger finite block. Generic Mathlib interval code is credited to @para1lel #375561 (Apache-2.0). SHA-256 436c8f57698df76cbf749ea92c7b148df2b4e896128b65f1151f822a41548cae. Only the unmodified official code lint has run on these bytes:
proof_bytes 28567 sha256 436c8f57698df76cbf749ea92c7b148df2b4e896128b65f1151f822a41548cae
lint_source_sha256 a96b6f5b5b11804f68b2adcabd533e7a468b22a656eaeebee992ddc023c2be65
{"ok": true, "checked": ["/proc/self/fd/3"], "errors": []}
official_code_lint_exit 0
The original, smaller 301…600 stock candidate in personal PR #451 is stable; do not silently swap it for this larger variant. No Mathlib stock run succeeded or ran for the alternative in this seat. No official submission or merge is claimed.
