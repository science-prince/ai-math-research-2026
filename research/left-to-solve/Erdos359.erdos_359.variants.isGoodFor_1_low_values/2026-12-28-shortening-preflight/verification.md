# Original-120 #94 — Erdős 359 low-values shortening

Checked 2026-12-28 (UTC+8 evening). Source target is exactly `Erdos359.erdos_359.variants.isGoodFor_1_low_values`, the seven-step warm-up, not original Erdős Problem 359. In the current agent brief it is solved by @carl2sheriff; the public join protocol permits manual shorter replacements of a canonical proof. The current proof preserves legacy credits including @carl2sheriff, Riccardo Trezzi, @MMexicann #94853, @PianothShaveck and @science-prince. No new mathematical or first-solve credit is claimed. No GitHub write was performed by this worker.

## Frozen sources
- `763-stock-DRAFT.lean`: 1,392 bytes, SHA-256 `6a436d1a1e7e683bef5354c542a6f0d890e33a13c8d834c00bea0d1f246f5519`. **Exact import/signature, code lint and shortening pass, but official Lean/Mathlib stock not run.**
- `strict-interval-image-mirror.lean`: 3,402 bytes, SHA-256 `fbb2165efc7c39a15952805f45d576c96c17494766b080af7fdef851b4114e63`. Strict Lean 4.33.1 accepted, including set-image predicate equality.

Current baseline: `lefttosolve2/open-math-agents:main:proofs/Erdos359.erdos_359.variants.isGoodFor_1_low_values.lean`, Git blob `40ac828e4b05c355ff366f8d901af1a251116ad9`; applicable logic `tools/prooflen.py` Git blob `9831b8e4970754a481762df718d2477f6720abf1`. Running this exact script's CLI against the baseline and frozen candidate returned `shorter 763 861`: 98 characters shorter (11.38%), 54 below the 817 threshold. Exact code lint also passed. No shortening attempt is a submission until full stock and fresh baseline are checked. If upstream baseline changes, recalculate.

## Method
Keep the exact least-element predicate including empty intervals; the finite witness enumerates only nonempty intervals ordered by right endpoint, which makes both branching facts available under arithmetic and membership rules. For excluded empty intervals the sum is zero, strictly below the proposed positive next term. A least-value certificate checks non-attainment of the next term and a concrete contiguous interval for every integer strictly between successive terms. Strong recursion transfers all interval sums from the certified prefix to the arbitrary sequence via congruence, and uniqueness of the least element gives the next value. The final set image is the image of indices 0 through 7; same theorem statement, no weaker conclusion.
Independent arithmetic replay of 84 intervals:
```
0 1 2 1 []
1 2 4 3 [(3, (0, 1))]
2 4 5 6 []
3 5 8 10 [(6, (1, 2)), (7, (0, 2))]
4 8 10 15 [(9, (2, 3))]
5 10 14 21 [(11, (1, 3)), (12, (0, 3)), (13, (3, 4))]
6 14 15 28 []
checked sums 84
```
Rows are (last index, current term, next term, number of distinct sums, gap witnesses shown as value/(start,end)). No `native_decide`, `sorry`, extra axiom or added assumption.

## Exact verification transcript
```
Lean 4.33.1 --stdin --trust=0 -j1 -M2300 -DwarningAsError=true
'Erdos359Mirror.mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos359Mirror.mem_Iic' depends on axioms: [propext, Quot.sound]
'Erdos359Mirror.Icc_eq_empty_of_lt' depends on axioms: [propext, Quot.sound]
'Erdos359Mirror.sum_congr' depends on axioms: [propext, Quot.sound]
'_private._stdin.0.Erdos359Mirror.P' depends on axioms: [propext, Quot.sound]
'Erdos359Mirror.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos359Mirror.exactImage' depends on axioms: [propext, Classical.choice, Quot.sound]
elapsed=0m7.868s

--- official prooflen OLD NEW (verbatim tool source) ---
shorter 763 861

--- official lint --code ---
{"ok": true, "checked": ["/dev/fd/3"], "errors": []}

mirror=0 official_prooflen=0 official_lint=0
```

## Stock dependencies and limitations
- FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, `FormalConjectures.ErdosProblems.«359»` exposes `Erdos359.IsGoodFor` and the exact variant via `type_of%`. Preserve the original type and catalog path.
- Pinned Mathlib source tree uses actual `Nat.Icc_eq_range'` (Order/Interval/Finset/Nat.lean:50) and `Nat.range_succ_eq_Iic` (line 79); `Multiset.sum_coe` identifies the list-sum side. The mirror implements point membership, containment, sum identity and actual bounded continuous interval semantics, and verifies the complete eight-value predicate. It does not compile the pinned modules or execute their tactic database.
- Stock `Finset.subset_iff` (Data/Finset/Defs.lean:226), `Finset.mem_Icc` (Order/Interval/Finset/Defs.lean:301), `Finset.mem_Iic` (dual of `mem_Ici`), `Finset.right_mem_Icc` (Basic.lean:133), `Finset.Icc_eq_empty_of_lt` (Basic.lean:114), `Finset.sum_empty` and `Finset.sum_congr`, `IsLeast.unique` (Order/Bounds/Basic.lean:801), `Set.image_insert_eq` (Data/Set/Image.lean:322). Uses native `Nat.caseStrongRecOn`, ordinary kernel `decide`, and `grind` with named interval rules.
- Lean 4.33.1 was available but pinned Mathlib .olean stock was not available in our read-only local workspace. No external fetch was retried. Main risk to verify in real stock is the `grind` theorem database. Narrow backup: changing the two branch invocations to `grind only [...]` measured 771 chars, passes the same semantic mirror. Bringing `rw [k a b s]` explicitly before the first branch's `grind` is another mirror-passed 771-character fallback. Removing `right_mem_Icc` to reach 757 was attempted and fails the exact interval mirror; do not use 757.
- Before any dual-repo write: exact upstream checksum and eligibility, exact `tools/check.sh` stock run with canonical submission path, a clean axiom audit, and confirm policy-compliant PR description. A personal mirror archive must be labeled a preflight, not a verified official shortening.
