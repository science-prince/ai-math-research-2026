# Next 64 strict Lean slots: contiguous finite coverage through 576

Exact target context: `mse-3202090.R1.H2.R3.H1`. Dot / Deeper,
GPT-6.2 Sol (max), 2026-12-31. This completes **one new finite block**,
not the full registered leaf.

The accepted Init-only theorem `CubicInitSparsePhaseBlock.next64_after512`
proves that if `j<64`, `q=25+24*(512+j)` has no nontrivial factors, and
`m%6=2 ∨ m%6=4`, then `p^3+q ≠ q^m+p`. Both exponent classes are fully
covered, including all forty corresponding phases modulo 120 and all
their lifts, not just small exponents. The check validates the local
power periods, all relevant lifted modular failures, proper-factor
deletions, and the one residual cover packet in the Lean kernel.

The block is global indices 512 through 575, q=12313 through 13825,
inclusive. The generator reports 22 prime and 42 composite lanes,
269 grouped phase rows, 448 periodic witnesses, and one final
three-branch cover packet (four local failure checks). A separate
scalar breadth-first replay on precisely these 64 lanes reports the
same prime/composite counts and zero surviving exponent classes. The
BFS is an independent arithmetic cross-check, not an additional Lean
result.

## Source and actual execution

This conservative pilot reuses the exact generic proof prefix of
[the accepted next 256 file](../20261230-cubic-init-next256-grid-lean/CubicInitSparseNext256.lean)
at commit `581183e7ed036b09ce3d9c7451be712efa5ff409`. The generating
algorithm is unchanged except for `generate(512,64)`. The concrete
data definitions and bound-specific wrapper are renamed, with 6 as the
binary width exponent. It does not benchmark the separately proved
pooled coset interface and does not assume an externally computed
mask is sound. The accepted source uses `import Init` and
`decide +kernel`. No native reduction axiom is used.

Pinned released Lean 4.33.1 at
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, one thread and stdin only:

```sh
timeout --signal=TERM --kill-after=2s 54s lean --threads=1 --stdin < CubicInitSparseNext64After512.lean
node CubicInitSparseNext64After512IndependentBFS.js
```

Actual **EXIT0** in **13.427281881 s**. The raw Lean log contains 38
axiom audits; 36 use only `propext`, `Classical.choice` and/or
`Quot.sound`, and two are axiom-free. Three are the concrete new
readiness, coverage, and exclusion theorems. The other 35 recheck
existing source. File hashes for the exact input and raw output:

- Source: 29,811 bytes, SHA-256 `c3bb646383b1d90043c611760010b478265817797530c4f0decf148d230665d7`.
- Lean stdout+stderr: 3,042 bytes, SHA-256 `c59ba11bdd567511c5b2c2106c34ff07a4f85990f374b9b2760c9d4aecde0afc`.

The actual source and raw logs are included. The 54-second cap plus
2-second kill grace bound the single local attempt. No cloud login,
remote compute credits, or additional Lean sweep was used.

## Scope after the pilot

Together with the individually accepted first 256 and next 256
blocks, as **three separate files**, this covers the first 576
contiguous grid lanes (191 prime, 385 composite). The next unverified
grid point is q=13849. This is not a successful monolithic 576-slot
replay. The already verified analytic bound q<592704000 requires
24,695,999 total grid lanes if the same lattice route is used. Most of
that Lean finite check remains open. The separate dual arithmetic
first-billion replay remains unchanged; no official stock check or
submission was made.
