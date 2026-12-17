# Independent Reviewer Audit Report — `oeis-a271671` (#33)

## 1. File & Size Check — **PASS**
- **File**: `proofs/oeis-a271671.lean`
- **Byte Size**: `524,153` bytes (`<= 524,288` bytes / 512 KiB; 135 bytes under limit), `3,748` lines.
- **SHA-256**: `0530f8525f3ae6121a44aa65af3b8766cc3019df71e93e008221216199f8f7e6`

## 2. Official Linter Check — **PASS**
- **Command**: `python3 -I tools/lint.py proofs/oeis-a271671.lean data/catalog.json` (exit code `0`)
- **Verified JSON Output**:
  - `"ok": true`
  - `"errors": []`
  - `"theorem": "OMA.solution"`
  - `"target": "type_of% @OMA.S_oeis_a271671.main"`
  - `"imports": "OMAStatements.S_oeis_a271671"`
  - `"decl": "OMA.S_oeis_a271671.main"`

## 3. Adversarial Code & Soundness Audit — **PASS**
- **Forbidden / Kernel-Bypass Construct Scan**: `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `csimp`, `opaque`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `set_option`, `local instance`, and `namespace OMA.S_` returned **0 matches**.
- **Target Integrity**: Imports `OMAStatements.S_oeis_a271671`, develops helpers inside `namespace OeisA271671`, proves `theorem solution_aux : type_of% @OMA.S_oeis_a271671.main`, and exposes `theorem OMA.solution : type_of% @OMA.S_oeis_a271671.main := OeisA271671.solution_aux` without modifying or weakening `OMA.S_oeis_a271671`.

## 4. Statement Fidelity & Official Check Log Audit — **PASS**
- **Statement Fidelity**: `OMAStatements/S_oeis_a271671.lean` and `statements/oeis-a271671.lean` are byte-for-byte identical (`1,920` bytes, `40` lines). `steps : Finset (Fin 8 → ℤ)` restricts `Finset.Icc (-1 : ℤ) 1` vectors to `∑ i, v i ^ 2 = 2` (112 steps), and `theorem main` asserts `∃ p : Fin 21 → Polynomial ℚ, (∀ i, (p i).natDegree ≤ 109) ∧ p 20 ≠ 0 ∧ ∀ n : ℕ, ∑ i : Fin 21, (p i).eval (n : ℚ) * (a (n + i) : ℚ) = 0`, faithfully matching OEIS A271671.
- **Verification Artifacts**:
  - `verdict_a271671.json`: `"verdict": "accepted"`, `"ok": true`, `"errors": []`, `"reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound"`, `OMA guard: ok`, `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`.
  - `check_log.txt`: `check times: lint=0.79 prepare=0.15 stage=1.13 build=28.59 lean=150.58 audit=0.07 total=181.30`.

---

## Final Sign-Off Verdict: **APPROVED**
UNVERIFIED / GAPS: None
