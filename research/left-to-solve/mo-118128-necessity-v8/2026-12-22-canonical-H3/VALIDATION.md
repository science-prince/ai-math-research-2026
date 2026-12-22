# Exact H3 Mathlib compatibility repair

This repairs the registered `mo-118128.R1.H3` candidate, not a weaker statement or a different reduction. The existing proof's imports, original credit, adapter, and literal `theorem OMA.solution : OMA.R_mo_118128_R1.H3 := Row59MathlibAdapter.exactH3` are byte-identical.

- Original SHA-256: `83338c65be6fc91c795da4e1a564935fbdc4d164b25b6cc01301b2211eee284c` (260,796 bytes).
- Repair SHA-256: `8d759907f549d2204b838efdf72904a04067c2bd584e00fd46bda28edb685a8d` (260,826 bytes), file `mo-118128.R1.H3.patched.lean`.
- Reproducible from original: `python patch_mathlib.py ORIGINAL OUTPUT`, or run `colab_patch_cell.py` (both end hashes checked in the Colab cell).
- The patch changes only nine proof-closing sequences and five comparison spellings; see `mathlib-repair.diff`.
  - Pinned Mathlib adds a global reflexivity rule for `≤`. In nine sites `rw` can already close `a ≤ a`. Writing `rw [...] <;> exact Nat.le_refl _` runs the unchanged fallback proof only if the goal survives. Original source lines 1115, 1118, 1571–1572, 1646–1647, 2367, 2489–2490, 4492–4493, 4882, 4885.
  - Pinned Mathlib globally defines `<i` (principal segment) and `<m` (strict matroid minor). Unspaced `r<i`, `0<m`, `0<inverse`, and `0<incl` can be lexed as those operators. Use `r < i`, `0 < m`, `0 < inverse`, and `0 < incl`. Original source lines 2808, 6275, 6606, 6691, 6695. The source-wide search found only these two *global* symbol/identifier comparison collisions; `<r` and `≤c` are scoped and not active here.
- Lean 4.33.1, `--threads=1 --trust=0 -DwarningAsError=true`, locally checked the entire extracted repaired Init core to `AffineGeometry59.rationalNecessity`; exit 0, ~45.5 s, and axiom list exactly `[propext, Classical.choice, Quot.sound]` (`init-core-patched.log`).
- Same entire core plus synthetic injection of relevant Mathlib lexing/reflexivity declarations passed exit 0, ~46.5 s, same axiom list (`simulated-mathlib-patched.log`). That injection is test-only and not part of the official candidate.
- These local tests **do not certify the exact full artifact against Mathlib or the upstream reduction**. Root must run the aligned stock checker on the exact artifact and record its real verdict before submission. No GitHub mutation by this worker.

## Follow-up from real pinned Mathlib diagnostics

The root's full direct Mathlib diagnostics confirmed the anticipated goal-closure and lexical errors, and uncovered two additional independent AC normalization failures in the earlier `termRec` proofs (original lines 439 and 977). Both goals are elementary natural-number multiplication associativity/commutativity; replace the failing `ac_rfl` with `simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]`. A strict Lean 4.33.1 prefix check recompiled both affected theorems successfully:
- `Mirror59.termRec`: propext, Quot.sound;
- `Mirror59.Row.termRec`: propext, Classical.choice, Quot.sound.

The **superseding candidate** is `mo-118128.R1.H3.repaired.lean` (260,930 bytes), SHA-256 `f0d62fe95b59cacda86721b921ae74df4b6781ac369940235d957fa98826a674`. Reproduce with `colab_patch_complete_cell.py` on the same frozen original. The complete cell was replayed independently and regenerated exactly the same bytes. The source imports, header and adapter are still byte-identical.

Full strict local core rerun of the superseding candidate also passed (exit 0, 44.827 s; `init-core-repaired.log`) with only the three standard axioms for `AffineGeometry59.rationalNecessity`. The parent started the stock checker on these exact bytes; no official verdict is inferred from local checks.

Superseding artifact also passed the targeted Mathlib lexer/reflexivity simulation again (48.133 s; exit 0, same three axioms; `simulated-mathlib-repaired.log`). This remains a local diagnostic only.

## Verified exact full artifact

The root ran the **unmodified upstream `tools/check.sh`** in the pinned Colab project against the superseding file with SHA-256 `f0d62fe95b59cacda86721b921ae74df4b6781ac369940235d957fa98826a674`. Observed result reported by the root:
- process exit **0**, verifier verdict **accepted**;
- lint **OK**, exact target **`OMA.R_mo_118128_R1.H3`**, statement guard **OK**;
- axioms: **`propext`, `Classical.choice`, `Quot.sound` only**;
- **198.52 s** wall time.

This is the real stock verification of the full Mathlib source and exact registered H3, not the synthetic core test. It is not a statement that the upstream website accepted a PR, that PR submission occurred, or that the entire parent problem was solved. The Wider worker made no external writes.
