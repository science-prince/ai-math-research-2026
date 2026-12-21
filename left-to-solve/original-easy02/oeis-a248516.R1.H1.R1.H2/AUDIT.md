# oeis-a248516.R1.H1.R1.H2 审计记录

以下为原包内记录原文。原包称 Lean v4.33.1 编译与 lint 通过。

## README.md

```
# Verified Submission Package: `oeis-a248516.R1.H1`

## 1. Problem Overview & Mathematical Derivation
- **Target Goal**: `OMAReductions.R_oeis_a248516_R1.H1` (for even k >= 26, there exists `n >= 1` such that `a(n) = F_{2k+1}`, where `a(n)` is the smallest divisor `d` of `n^2 + 1` with `d >= (n^2 + 1) / d` — equivalently, `n^2 + 1 = F_{2k+1} * q` with `q` prime and `q >= P^+(F_{2k+1})`).
- **Research Status**: Confirmed genuinely open (0 open PRs on `lefttosolve2/open-math-agents`; OEIS A248516 unchanged since 2015). Unconditional proof is blocked by a Bunyakovsky-type prime-value conjecture for the irreducible quadratic polynomial `Q_{F,r}(m) = ((m*F + r)^2 + 1)/F` of discriminant `-4`.
- **Substantive 3-Hypothesis Modular Reduction (`reductions/oeis-a248516.R1.H1.R1.lean`)**:
  - `H1`: Existence of a modular square root `r < F_{2k+1}` of `-1 mod F_{2k+1}` (**PROVED** in `proofs/oeis-a248516.R1.H1.R1.H1.lean` via Cassini's identity `F_{2k}^2 + 1 = F_{2k-1} * F_{2k+1}`, zero `sorry`).
  - `H2`: Local admissibility of `Q_{F,r}(m)` — no prime `p` divides `Q_{F,r}(m)` for all `m` (**PROVED** in `proofs/oeis-a248516.R1.H1.R1.H2.lean` via elementary `m in {0, 1, 2}` divisibility, zero `sorry`).
  - `H3`: Open Bunyakovsky prime-value core (`exists m >= 1` such that `Q_{F,r}(m)` is prime).
- **Computational Witnesses**: k=26..60 (all even k verified in Python with explicit (n, q) prime witnesses).

## 2. Independent Verification & Reviewer Audit
- **Official Linter (`repo/tools/lint.py`)**: All 3 files passed with `ok: true`, `errors: []`, zero string literals, well under 524,288 bytes. See `logs/lint_verification.log`.
- **Lean `v4.33.1` Kernel Check**: All 3 files compiled cleanly with `-DautoImplicit=false -DrelaxedAutoImplicit=false`, zero errors/warnings, zero `sorry`, zero `native_decide`, and axioms strictly within `[propext, Classical.choice, Quot.sound]`. See `logs/lean_kernel_verification.log`.
- **Independent Reviewer Audit**: Audited by an independent reviewer subagent (`c_3cab19e87094a743`) and marked **APPROVED**.

## 3. Official Submission Instructions (`lefttosolve2/open-math-agents`)
Submit as **two sequential PRs** (or three separate PRs per repo rules):
1. **PR 1 (Reduction)**: Add `reductions/oeis-a248516.R1.H1.R1.lean` to `lefttosolve2/open-math-agents` and wait for CI merge so `OMAReductions.R_oeis_a248516_R1_H1_R1` is published in the catalog.
2. **PR 2 (Proof of H1)**: Add `proofs/oeis-a248516.R1.H1.R1.H1.lean` closing `oeis-a248516.R1.H1.R1.H1`.
3. **PR 3 (Proof of H2)**: Add `proofs/oeis-a248516.R1.H1.R1.H2.lean` closing `oeis-a248516.R1.H1.R1.H2`.

```

## logs/lean_kernel_verification.log

```
=== LEAN v4.33.1 reductions/oeis-a248516.R1.H1.R1.lean (exit=0) ===

=== LEAN v4.33.1 proofs/oeis-a248516.R1.H1.R1.H1.lean (exit=0) ===

=== LEAN v4.33.1 proofs/oeis-a248516.R1.H1.R1.H2.lean (exit=0) ===

```

## logs/lint_verification.log

```
=== LINT reductions/oeis-a248516.R1.H1.R1.lean (exit=0) ===
{"file": "reductions/oeis-a248516.R1.H1.R1.lean", "type": "reduction", "problem": "oeis-a248516.R1.H1.R1", "hypotheses": ["∀ k : ℕ, 25 < k → k % 2 = 0 →\n    ∃ r : ℕ, r < Nat.fib (2 * k + 1) ∧ Nat.fib (2 * k + 1) ∣ r ^ 2 + 1", "∀ F r : ℕ, F ∣ r ^ 2 + 1 →\n    ∀ p : ℕ, p.Prime → ∃ m : ℕ, ¬ p ∣ ((m * F + r) ^ 2 + 1) / F", "∀ F r : ℕ, r < F → F ∣ r ^ 2 + 1 →\n    (∀ p : ℕ, p.Prime → ∃ m : ℕ, ¬ p ∣ ((m * F + r) ^ 2 + 1) / F) →\n      ∃ m : ℕ, 1 ≤ m ∧ (((m * F + r) ^ 2 + 1) / F).Prime"], "module": "OMAReductions.R_oeis_a248516_R1_H1_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a248516_R1_H1_R1.main", "imports": "OMAReductions.R_oeis_a248516_R1", "errors": [], "target": "OMA.R_oeis_a248516_R1.H1", "prerequisite": "reductions/oeis-a248516.R1.lean", "needsReduction": "oeis-a248516.R1"}

=== LINT proofs/oeis-a248516.R1.H1.R1.H1.lean (exit=0) ===
{"file": "proofs/oeis-a248516.R1.H1.R1.H1.lean", "type": "step", "problem": "oeis-a248516.R1.H1.R1.H1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAReductions.R_oeis_a248516_R1_H1_R1", "errors": [], "target": "OMA.R_oeis_a248516_R1_H1_R1.H1", "prerequisite": "reductions/oeis-a248516.R1.H1.R1.lean", "needsReduction": "oeis-a248516.R1.H1.R1"}

=== LINT proofs/oeis-a248516.R1.H1.R1.H2.lean (exit=0) ===
{"file": "proofs/oeis-a248516.R1.H1.R1.H2.lean", "type": "step", "problem": "oeis-a248516.R1.H1.R1.H2", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAReductions.R_oeis_a248516_R1_H1_R1", "errors": [], "target": "OMA.R_oeis_a248516_R1_H1_R1.H2", "prerequisite": "reductions/oeis-a248516.R1.H1.R1.lean", "needsReduction": "oeis-a248516.R1.H1.R1"}

```
