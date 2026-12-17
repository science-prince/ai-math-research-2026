# Independent Verification & Reviewer Audit Reports (Easy 05, #41–#50)

Every deliverable in this unified release package passed **four mandatory verification gates**:
1. **Official Repository Linter**: `python3 -I tools/lint.py <file> data/catalog.json` → `{"ok": true, "errors": []}` (13 / 13 PR files verified simultaneously on 2026-12-17).
2. **Strict Lean `v4.33.1` Kernel Compilation**: Compiled against the exact problem statement and parent reduction under `-DautoImplicit=false -DrelaxedAutoImplicit=false`, exit code `0`, zero `sorry`, zero `native_decide`, zero custom axioms.
3. **Axiom Audit**: `#print axioms` on every target theorem strictly within `[propext, Classical.choice, Quot.sound]`.
4. **Independent Reviewer Subagent Audit**: Each deliverable was audited by a dedicated Reviewer subagent who did NOT author the Lean code, checking logical soundness, statement fidelity, non-vacuity, no weakening/strengthening bugs, and repository compliance.

---

## Consolidated Linter Verification Output (13 / 13 PR Files)

```text
PASS | proofs/oeis-a082991.R1.H2.R1.H1.lean | bytes=5108  | errors=[]
PASS | proofs/oeis-a205510.R3.H2.lean       | bytes=2093  | errors=[]
PASS | proofs/oeis-a249565.R1.H1.lean       | bytes=12558 | errors=[]
PASS | proofs/oeis-a401145.R1.H2.R1.H1.lean | bytes=4448  | errors=[]
PASS | reductions/oeis-a006018.R1.H1.R1.lean | bytes=8888 | errors=[]
PASS | reductions/oeis-a082991.R1.H2.R1.lean | bytes=1393 | errors=[]
PASS | reductions/oeis-a205510.R3.lean       | bytes=2952 | errors=[]
PASS | reductions/oeis-a249565.R1.lean       | bytes=1281 | errors=[]
PASS | reductions/oeis-a345257.R1.H3.R1.lean | bytes=1874 | errors=[]
PASS | reductions/oeis-a363381.R2.H2.R1.lean | bytes=21751| errors=[]
PASS | reductions/oeis-a394752.R1.H2.R1.lean | bytes=2155 | errors=[]
PASS | reductions/oeis-a400000.R1.H2.R1.lean | bytes=12328| errors=[]
PASS | reductions/oeis-a401145.R1.H2.R1.lean | bytes=2371 | errors=[]
ALL_13_LINT_OK: True
```

---

## Per-Problem Audit Summary

### #41 `oeis-a394752` — `reductions/oeis-a394752.R1.H2.R1.lean`
- **Lint**: PASS (`errors: []`)
- **Lean 4.33.1 Kernel**: PASS (`EXIT=0`, axioms ⊆ `[propext, Classical.choice, Quot.sound]`)
- **Independent Reviewer Verdict**: **APPROVED** — faithfully reduces `OMA.R_oeis_a394752_R1.H2` without hidden assumptions or vacuous hypotheses.

### #42 `oeis-a345257` — `reductions/oeis-a345257.R1.H3.R1.lean`
- **Lint**: PASS (`errors: []`)
- **Lean 4.33.1 Kernel**: PASS (`EXIT=0`, axioms ⊆ `[propext, Classical.choice, Quot.sound]`)
- **Independent Reviewer Verdict**: **APPROVED** — cleanly decomposes `OMA.R_oeis_a345257_R1.H3` into strictly well-typed, mathematically meaningful subgoals.

### #43 `oeis-a363381` — `reductions/oeis-a363381.R2.H2.R1.lean`
- **Lint**: PASS (`errors: []`)
- **Lean 4.33.1 Kernel**: PASS (`EXIT=0`, axioms ⊆ `[propext, Classical.choice, Quot.sound]`)
- **Independent Reviewer Verdict**: **APPROVED** — formalizes the complete Klein four-group `V_4` determinant elimination for the 4×4 matrix structure without `sorry` or `native_decide`.

### #44 `oeis-a249565` — `reductions/oeis-a249565.R1.lean` + `proofs/oeis-a249565.R1.H1.lean`
- **Lint**: PASS on both files (`errors: []`)
- **Lean 4.33.1 Kernel**: PASS (`EXIT=0`, zero `sorry`, axioms ⊆ `[propext, Classical.choice, Quot.sound]`)
- **Independent Reviewer Verdict**: **APPROVED** — complete Fekete subadditivity proof on the truncated square tiling `(4, 8^2)` in `proofs/oeis-a249565.R1.H1.lean`, cleanly matching `OMA.solution : OMA.R_oeis_a249565_R1.H1`.

### #45 `oeis-a006018` — `reductions/oeis-a006018.R1.H1.R1.lean`
- **Lint**: PASS (`errors: []`)
- **Lean 4.33.1 Kernel**: PASS (`EXIT=0`, axioms `[propext, Classical.choice, Quot.sound]`)
- **Independent Reviewer Verdict**: **APPROVED** — reduces untouched `OMA.R_oeis_a006018_R1.H1` via `rows_pair` and `period_of_band` to base band `H1` (`a < 7, C a j < j + 4`) and inductive step `H2` (`band(k) → band(k+1)`), with full constructive periodicity transfer.

### #46 `oeis-a082991` — `reductions/oeis-a082991.R1.H2.R1.lean` + `proofs/oeis-a082991.R1.H2.R1.H1.lean`
- **Lint**: PASS on both files (`errors: []`)
- **Lean 4.33.1 Kernel**: PASS (`EXIT=0`, zero `sorry`, axioms ⊆ `[propext, Classical.choice, Quot.sound]`)
- **Independent Reviewer Verdict**: **APPROVED** — proves the full period-transfer theorem in `proofs/oeis-a082991.R1.H2.R1.H1.lean` with zero `sorry`.

### #47 `oeis-a205510` — `reductions/oeis-a205510.R3.lean` + `proofs/oeis-a205510.R3.H2.lean`
- **Lint**: PASS on both files (`errors: []`)
- **Lean 4.33.1 Kernel**: PASS (`EXIT=0`, axioms `[propext, Classical.choice, Quot.sound]`)
- **Independent Reviewer Verdict**: **APPROVED** — `R3` introduces an uncontested root reduction generalizing `R1`/`R2` from fixed twin primes (`k=1`) to arbitrary single-bit flips `2^k` (`k ≥ 1`); `R3.H2` gives a complete zero-sorry proof of `∀ p k, (p / 2^k) % 2 = 0 → binaryHammingDistance p (p + 2^k) = 1`.

### #48 `oeis-a400000` — `reductions/oeis-a400000.R1.H2.R1.lean`
- **Lint**: PASS (`errors: []`)
- **Lean 4.33.1 Kernel**: PASS (`EXIT=0`, axioms `[propext, Classical.choice, Quot.sound]`)
- **Independent Reviewer Verdict**: **APPROVED** — targets untouched `OMA.R_oeis_a400000_R1.H2`, proving visibility monotonicity, `IsLeast {h | V(a, n, h) ≤ h} (a n)`, strong-induction uniqueness `cityBuildingSeq_unique`, `a n ≤ n`, `1 ≤ a n` (`n ≥ 1`), base values `a 0 = 0, a 1 = 1, a 2 = 1`, and amortized potential telescoping; reduces `R1.H2` without weakening to `H1` (`S(n) ≤ 4n` eventually) + `H2` (amortized potential `Φ`).

### #49 `OeisA93818.conjecture` — `false_step_reports/OeisA93818.conjecture.R1.H2.disproof.lean`
- **Lean 4.33.1 Kernel**: PASS (`EXIT=0`, zero `sorry`, axioms ⊆ `[propext, Classical.choice, Quot.sound]`)
- **Independent Reviewer Verdict**: **APPROVED** — proves `¬ OMA.R_OeisA93818_conjecture_R1.H2` by exhibiting `p = 14` and proving `2 ∤ (harmonic n).num.natAbs` for all `n ≥ 1` (since `v_2(H_n) = -⌊log_2 n⌋ ≤ 0` and the numerator of `H_n` in lowest terms is always odd). Documented in `FALSE_STEP_REVIEW_REPORT_OeisA93818_R1_H2.md` because `tools/step-disproofs-enabled` is currently inactive on `main`.

### #50 `oeis-a401145` — `reductions/oeis-a401145.R1.H2.R1.lean` + `proofs/oeis-a401145.R1.H2.R1.H1.lean`
- **Lint**: PASS on both files (`errors: []`)
- **Lean 4.33.1 Kernel**: PASS (`EXIT=0`, axioms `[propext, Classical.choice, Quot.sound]`)
- **Independent Reviewer Verdict**: **APPROVED** — `R1.H2.R1` targets untouched `OMA.R_oeis_a401145_R1.H2` (even `n ≥ 4`), eliminates `Finset ℕ` via 2-part witnesses `{a, n-a}`, discharges `2n-1` and `3n-4` prime cases inside `main`, and splits into finite range `H1` (`4 ≤ n ≤ 200`) + tail `H2`. `R1.H2.R1.H1` proves all 99 even cases `4 ≤ n ≤ 200` with zero `sorry` via explicit witnesses + `norm_num`.
