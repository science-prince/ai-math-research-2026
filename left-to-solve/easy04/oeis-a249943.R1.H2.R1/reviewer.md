# Independent Review: `oeis-a249943.R1.H2.R1`

- **Verdict**: **APPROVED**
- **File**: `/working_dir/c_963341a5dc2a3b9d/oma_work/reductions/oeis-a249943.R1.H2.R1.lean`
- **Verdict JSON**: `/working_dir/c_963341a5dc2a3b9d/verdict_a249943_R1_H2_R1.json`

## 1. File Integrity & Size
- **Size**: `7,446` bytes (`≤ 524,288` bytes limit) — **PASS**
- **SHA-256**: `9f55fa9846b736ff3c750bb72d03226e839244473f3cdd1f41216cac48597097`

## 2. Linter (`tools/lint.py`)
- Ran `python3 -I tools/lint.py reductions/oeis-a249943.R1.H2.R1.lean data/catalog.json`:
  - `"ok": true`
  - `"errors": []`
  - `"module": "OMAReductions.R_oeis_a249943_R1_H2_R1"`
  - `"theorem": "OMA.R_oeis_a249943_R1_H2_R1.main"`
  - `"target": "OMA.R_oeis_a249943_R1.H2"`
  - `"prerequisite": "reductions/oeis-a249943.R1.lean"` (`"needsReduction": "oeis-a249943.R1"`)

## 3. Kernel Verdict & Axiom Audit
- From `/working_dir/c_963341a5dc2a3b9d/verdict_a249943_R1_H2_R1.json`:
  - `"verdict": "accepted"`
  - `"reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound"`
  - Log confirms `OMA guard: ok` and `'OMA.R_oeis_a249943_R1_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]`.

## 4. Source & Mathematical Soundness Audit
- **Forbidden constructs**: `sorry` (0), `admit` (0), `native_decide` (0), `axiom` (0), `unsafe` (0), `implemented_by` (0), string literals `"` (0). Uses `decide +kernel` (line 95) and `decide` (lines 98, 125, 138) only.
- **Signature match**: `theorem main : H1 → H2 → H3 → OMA.R_oeis_a249943_R1.H2` matches `OMA.R_oeis_a249943_R1.H2 : ∀ n : ℕ, 1 ≤ n → 19 * b n ≤ 43 * n`.
- **Mathematical soundness & non-triviality**:
  - `hcop_iff`, `hncop_iff`, and `hnext` soundly bridge `Nat.sInf` in `next` to decidable bounded `Finset.Icc` checks.
  - `hstep` (`decide +kernel`), `hterms`, `hrev_getD`, and `hy_pref` rigorously verify the first 43 terms of `A098550` (`y 1 = 1` through `y 43 = 19`).
  - `hpref_cov` (`decide`) proves the sharp finite prefix `1 ≤ m ≤ 19` (`19 * i ≤ 43 * m`, tight at `m = 19, i = 43`).
  - `h_entry` splits `m > 19` into `Even m` (`H1`), `Odd m ∧ ¬ m.Prime` (`H2`), and `m.Prime` (`H3`), and `Nat.sInf_le` at `43 * n / 19` yields `19 * b n ≤ 43 * n`. All three sub-hypotheses are clean, non-vacuous, and mathematically faithful.
