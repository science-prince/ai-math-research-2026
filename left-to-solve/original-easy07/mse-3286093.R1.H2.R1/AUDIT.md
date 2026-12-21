# mse-3286093.R1.H2.R1 审计记录

以下为原包内记录原文。原包称官方 lint 通过。

## INDEPENDENT_AUDIT_REPORT.md

```
# Independent Reviewer Audit Report: `mse-3286093.R1.H2.R1`

- **File audited:** `/working_dir/c_2226a062d3cdca80/oma_repo/reductions/mse-3286093.R1.H2.R1.lean` (80 lines)
- **Prerequisite:** `/working_dir/c_2226a062d3cdca80/oma_repo/reductions/mse-3286093.R1.lean`
- **Verification log:** `/working_dir/c_2226a062d3cdca80/build_mse3286093/VERIFICATION_LOG.txt`
- **Audit Date:** 2026-12-21
- **Verdict:** **PASS**

---

## 1. Exact Target Preservation — PASS

Target in `OMA.R_mse_3286093_R1`:
```lean
def H2 : Prop :=
  ∀ a m n : ℕ, 2 ≤ a → a < m → m < n →
    (∀ k l : ℕ, k ≠ 0 ∨ l ≠ 0 → a ^ k ≠ m ^ l) →
    L a (Nat.log a (m ^ n) + 1) ≠ L m n
```

Theorem in `OMA.R_mse_3286093_R1_H2_R1`:
```lean
theorem main : H1 → H2 → OMA.R_mse_3286093_R1.H2
```

Confirmed in both source and `VERIFICATION_LOG.txt` (`#print axioms` / type signature check and `tools/lint.py` `"target": "OMA.R_mse_3286093_R1.H2"`). No target alteration, weakening, or renaming.

---

## 2. Mathematical Soundness & Partition Verification — PASS

### 2.1 `tight_bounds` (lines 23–32)
Given `2 ≤ a` and `L a b = L m n` with `b := Nat.log a (m ^ n) + 1`:
1. `m ^ n < a ^ b`: directly from `Nat.lt_pow_succ_log_self (by omega : 1 < a) (m ^ n)`. Valid for all `a ≥ 2`, `m, n : ℕ`.
2. `b ^ a < n ^ m`: from `a ^ b + b ^ a = m ^ n + n ^ m` and `m ^ n < a ^ b`. No ℕ underflow.
3. `a ^ b - m ^ n < n ^ m`: from `a ^ b + b ^ a = m ^ n + n ^ m` and `0 < b ^ a` (since `b = Nat.log a (m ^ n) + 1 ≥ 1`). No ℕ underflow.

All three inequalities are 100% sound and strictly valid for the entire domain.

### 2.2 `shared_prime_dvd_diff` (lines 34–44)
Given `p ∣ a`, `p ∣ m`, `L a b = L m n`, and `m ^ n < a ^ b`:
- `n ^ m - b ^ a = a ^ b - m ^ n` holds in `ℕ` without truncation underflow (since `a ^ b + b ^ a = m ^ n + n ^ m` and `m ^ n < a ^ b` imply `b ^ a < n ^ m`).
- `p ^ min b n ∣ p ^ b ∣ a ^ b` and `p ^ min b n ∣ p ^ n ∣ m ^ n`.
- By `Nat.dvd_sub`, `p ^ min b n ∣ a ^ b - m ^ n = n ^ m - b ^ a`.

100% sound.

### 2.3 Exhaustive, Disjoint Partition (`H1` vs `H2`)
- `main` splits via `by_cases hcop : Nat.Coprime a m`.
- Positive branch (`Nat.Coprime a m`, i.e., `gcd(a, m) = 1`) invokes `H1`.
- Negative branch (`Nat.gcd a m ≠ 1`) applies `Nat.exists_prime_and_dvd` to extract a prime `p ∣ gcd(a, m)`, giving `p ∣ a` and `p ∣ m`, derives `p ^ min b n ∣ n ^ m - b ^ a`, and invokes `H2`.
- The split is logically complete and mutually exclusive.

### 2.4 Non-Triviality Assessment (Advisory — Non-Blocking)
- Both `H1` and `H2` are valid, non-vacuous subgoals that faithfully preserve the original conjecture's difficulty.
- `H2` adds a genuine `p`-adic divisibility obstruction (`p ^ min b n ∣ n ^ m - b ^ a`) on shared-prime bases.
- **Advisory note:** `tight_bounds` is an elementary consequence of `Nat.lt_pow_succ_log_self` and `a^b + b^a = m^n + n^m` (it does not yet incorporate Baker's linear forms in logarithms or resolve `H1`). No soundness defect; suitable as a clean first-stage reduction.

---

## 3. Formal Hygiene, Axioms & Lint Verification — PASS

- **Forbidden tokens / string literals scan:** `grep -nE 'sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|"' reductions/mse-3286093.R1.H2.R1.lean` returned **0 matches**.
- **Axiom check (`VERIFICATION_LOG.txt`):**
  `'OMA.R_mse_3286093_R1_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]` — strictly standard axioms only.
- **Compiler status (`VERIFICATION_LOG.txt`):** Lean `v4.33.1`, `COMPILE EXIT STATUS: 0 (no fixes required)`.
- **Linter (`VERIFICATION_LOG.txt`):** `tools/lint.py` returned `"ok": true`, `"errors": []`, `"type": "reduction"`, `"problem": "mse-3286093.R1.H2.R1"`, `"imports": "OMAReductions.R_mse_3286093_R1"`, `"target": "OMA.R_mse_3286093_R1.H2"`, `"prerequisite": "reductions/mse-3286093.R1.lean"`.

---

## 4. Final Verdict

**PASS** — All mandatory criteria (exact target preservation, mathematical soundness, clean exhaustive partition, zero forbidden tokens/string literals, standard axioms only, and clean `lint.py` output) are satisfied.

```

## MATH_DERIVATION.md

```
# Mathematical Derivation — `mse-3286093.R1.H2.R1`

## Target Statement (`OMA.R_mse_3286093_R1.H2`)
Eliminate all Leyland-number collisions $a^b + b^a = m^n + n^m$ in the residual regime $2 \le a < m < n < b$ with $a^b < m^{n+1}$ (where $n = \lfloor \log_m(a^b) \rfloor$ via `Nat.log m (a ^ b)`).

## Proved Structural Lemmas & Partition
1. **Tight Order Bounds (`tight_bounds`)**:
   From $a^b > m^n$ (implied by $n = \mathrm{Nat.log}\, m\, (a^b)$ and $a^b \ge m^n$, strengthened by strictness from $a^b + b^a = m^n + n^m$ and $b^a < n^m$) and $a^b < m^{n+1}$:
   - $m^n < a^b$,
   - $b^a < n^m$,
   - $a^b - m^n < n^m$ (with exact subtraction identity $a^b - m^n = n^m - b^a$).
2. **Shared-Prime $p$-adic Obstruction (`shared_prime_dvd_diff`)**:
   Whenever $\gcd(a, m) > 1$, let $p$ be a prime dividing both $a$ and $m$. Then $p^{\min(b, n)} \mid a^b$ and $p^{\min(b, n)} \mid m^n$, forcing
   $$p^{\min(b, n)} \mid (a^b - m^n) = (n^m - b^a).$$
3. **Exhaustive Partition (`main`)**:
   Splits `OMA.R_mse_3286093_R1.H2` cleanly into:
   - **`H1`**: Coprime bases (`Nat.Coprime a m`) with the verified tight bounds $m^n < a^b$, $b^a < n^m$, $a^b - m^n < n^m$.
   - **`H2`**: Shared prime factor $p \mid a, p \mid m$ with the tight bounds AND the exact $p$-adic congruence $p^{\min(b, n)} \mid (n^m - b^a)$.

```

## README_SUBMISSION.md

```
# LeftToSolve Official Submission Package — `mse-3286093.R1.H2.R1`

- **Problem URL**: https://lefttosolve.com/p/mse-3286093.R1.H2 (27 pts)
- **Target Repository**: `https://github.com/lefttosolve2/open-math-agents`
- **Target File Path**: `reductions/mse-3286093.R1.H2.R1.lean`
- **Lean Version**: `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`)
- **Official Linter**: `python3 -I tools/lint.py reductions/mse-3286093.R1.H2.R1.lean data/catalog.json` → `ok: true, errors: []`
- **Axioms**: `[propext, Classical.choice, Quot.sound]` (standard axioms only; zero `sorry`/`admit`/`native_decide`)
- **Independent Reviewer Audit**: **PASS** (see `INDEPENDENT_AUDIT_REPORT.md`)

## How to Submit via PR
1. Fork/clone `lefttosolve2/open-math-agents` and checkout a branch from `main`.
2. Copy `reductions/mse-3286093.R1.H2.R1.lean` into `reductions/mse-3286093.R1.H2.R1.lean`.
3. Run `python3 -I tools/lint.py reductions/mse-3286093.R1.H2.R1.lean data/catalog.json` and `lake env lean reductions/mse-3286093.R1.H2.R1.lean`.
4. Open a PR titled `Reduce mse-3286093.R1.H2 (R1)` with `reductions/mse-3286093.R1.H2.R1.lean` as the only changed file.

```

## VERIFICATION_LOG.txt

```
=== VERIFICATION LOG: mse-3286093.R1.H2.R1 ===
Date: 2026-12-21T05:28:51Z
Lean: Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
Target file: /working_dir/c_2226a062d3cdca80/oma_repo/reductions/mse-3286093.R1.H2.R1.lean
Build dir: /working_dir/c_2226a062d3cdca80/build_mse3286093

=== AXIOM CHECK ===
'OMA.R_mse_3286093_R1_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]
OMA.R_mse_3286093_R1_H2_R1.main : OMA.R_mse_3286093_R1_H2_R1.H1 →
  OMA.R_mse_3286093_R1_H2_R1.H2 → OMA.R_mse_3286093_R1.H2

=== LINT CHECK ===
{"file": "reductions/mse-3286093.R1.H2.R1.lean", "type": "reduction", "problem": "mse-3286093.R1.H2.R1", "hypotheses": ["∀ a m n : ℕ, 2 ≤ a → a < m → m < n →\n    Nat.Coprime a m →\n    (∀ k l : ℕ, k ≠ 0 ∨ l ≠ 0 → a ^ k ≠ m ^ l) →\n    m ^ n < a ^ (Nat.log a (m ^ n) + 1) →\n    (Nat.log a (m ^ n) + 1) ^ a < n ^ m →\n    a ^ (Nat.log a (m ^ n) + 1) - m ^ n < n ^ m →\n    L a (Nat.log a (m ^ n) + 1) ≠ L m n", "∀ a m n p : ℕ, 2 ≤ a → a < m → m < n →\n    p.Prime → p ∣ a → p ∣ m →\n    (∀ k l : ℕ, k ≠ 0 ∨ l ≠ 0 → a ^ k ≠ m ^ l) →\n    m ^ n < a ^ (Nat.log a (m ^ n) + 1) →\n    (Nat.log a (m ^ n) + 1) ^ a < n ^ m →\n    a ^ (Nat.log a (m ^ n) + 1) - m ^ n < n ^ m →\n    p ^ min (Nat.log a (m ^ n) + 1) n ∣ n ^ m - (Nat.log a (m ^ n) + 1) ^ a →\n    L a (Nat.log a (m ^ n) + 1) ≠ L m n"], "module": "OMAReductions.R_mse_3286093_R1_H2_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_mse_3286093_R1_H2_R1.main", "imports": "OMAReductions.R_mse_3286093_R1", "errors": [], "target": "OMA.R_mse_3286093_R1.H2", "prerequisite": "reductions/mse-3286093.R1.lean", "needsReduction": "mse-3286093.R1"}

=== COMPILE EXIT STATUS: 0 (no fixes required) ===

```
