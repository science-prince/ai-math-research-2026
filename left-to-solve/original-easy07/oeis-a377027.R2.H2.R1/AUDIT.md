# oeis-a377027.R2.H2.R1 审计记录

以下为原包内记录原文。原包称官方 lint 通过。

## INDEPENDENT_AUDIT_REPORT.md

```
# Independent Reviewer Audit Report: `oeis-a377027.R2.H2.R1`

- **Date**: `2026-12-21`
- **Target File**: `/working_dir/c_2226a062d3cdca80/oma_repo/reductions/oeis-a377027.R2.H2.R1.lean`
- **Parent Reduction**: `/working_dir/c_2226a062d3cdca80/oma_repo/reductions/oeis-a377027.R2.lean` (`OMA.R_oeis_a377027_R2.H2`)
- **Verification Log**: `/working_dir/c_2226a062d3cdca80/build_a377027/VERIFICATION_LOG.txt`
- **Verdict**: **`PASS`**

---

## 1. Exact Target Preservation
- `OMA.R_oeis_a377027_R2.H2` (in `reductions/oeis-a377027.R2.lean`):
  ```lean
  def H2 : Prop :=
    ∀ a : ℕ → ℕ, IsA377027 a → ∃ q C : ℕ, ∀ M : ℕ,
      (q + 1) * ((Finset.Ioc M (2 * M)).filter (fun j => 0 < count a (2 * M) j)).card ≤
        q * ((Finset.Ioc M (2 * M)).filter (fun j => a j = 1)).card + C
  ```
- Exported theorem (`#check` in `VERIFICATION_LOG.txt`):
  ```lean
  OMA.R_oeis_a377027_R2_H2_R1.main :
    OMA.R_oeis_a377027_R2_H2_R1.H1 →
    OMA.R_oeis_a377027_R2_H2_R1.H2 →
    OMA.R_oeis_a377027_R2.H2
  ```
- **Result**: Exact match; target statement is neither altered nor weakened.

## 2. Mathematical Soundness & Empirical Consistency
- **Decoupled hypotheses**:
  - `H1`: `∀ a, IsA377027 a → ∃ C₁ : ℕ, ∀ M, 12 * S(M) ≤ M + C₁` (upper density `S(M) ≤ M/12 + O(1)`).
  - `H2`: `∀ a, IsA377027 a → ∃ C₂ : ℕ, ∀ M, M ≤ 6 * O(M) + C₂` (lower density `O(M) ≥ M/6 - O(1)`).
- **Soundness of `main`**:
  - Choosing `q = 1` and `C = C₁ + C₂`: `12 * S(M) ≤ M + C₁ ≤ 6 * O(M) + C₁ + C₂` implies `2 * S(M) ≤ O(M) + (C₁ + C₂)` for all `M : ℕ`, verified directly by `omega`.
- **Soundness of `seen_first_mul`**:
  - For any `j ≥ 2` with `0 < count a N j`, takes the least `n ∈ [1, N]` with `a n = j`. Since `a 1 = 1 ≠ j`, `n ≥ 2`. The novel branch gives `a n = a (a (n - 1))` with `1 ≤ a (n - 1) < n` (contradicting minimality), and the reset branch gives `a n = 1` (contradicting `j ≥ 2`). Thus `j` must arise from the multiplicative branch `j = k * a (n - 1)` with `k = count a (n - 1) (a (n - 1)) ≥ 2`. Completely sound.
- **Empirical check** (Python simulation of A377027 up to `2M = 40000`, matching `a[1..20] = [1, 1, 2, 1, 3, 2, 4, 1, 4, 8, 1, 5, 3, 6, 2, 6, 12, 5, 10, 8]`):
  | `M` | `S(M)` | `S(M)/M` | `O(M)` | `O(M)/M` | `12S - M` | `M - 6O` | `2S - O` |
  |---:|---:|---:|---:|---:|---:|---:|---:|
  | 500 | 17 | 0.0340 | 104 | 0.2080 | -296 | -124 | -70 |
  | 1000 | 50 | 0.0500 | 209 | 0.2090 | -400 | -254 | -109 |
  | 5000 | 249 | 0.0498 | 1007 | 0.2014 | -2012 | -1042 | -509 |
  | 10000 | 455 | 0.0455 | 2043 | 0.2043 | -4540 | -2258 | -1133 |
  | 15000 | 666 | 0.0444 | 3055 | 0.2037 | -7008 | -3330 | -1723 |
  | 20000 | 882 | 0.0441 | 4124 | 0.2062 | -9416 | -4744 | -2360 |
  - Both decoupled bounds hold with substantial margin (`S/M ≈ 0.0441 < 0.0833 = 1/12`; `O/M ≈ 0.2062 > 0.1667 = 1/6`), matching the claimed empirical figures (`S(M) ≈ 0.0449 M`, `O(M) ≈ 0.2059 M`).

## 3. Hygiene, Axioms & Lint Check
- **Forbidden tokens scan** (`grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|partial)\b|"'`): **CLEAN** (0 hits; no string literals).
- **Axioms** (`VERIFICATION_LOG.txt`, `AXIOM_EXIT=0`): `[propext, Classical.choice, Quot.sound]` only.
- **Lint** (`python3 -I tools/lint.py reductions/oeis-a377027.R2.H2.R1.lean data/catalog.json`): `ok: true`, `errors: []`, `type: "reduction"`, `problem: "oeis-a377027.R2.H2.R1"`, `target: "OMA.R_oeis_a377027_R2.H2"`.

## 4. Non-Blocking Notes
1. `count_mono` (line 34) and `seen_first_mul` (line 42) are valid `private lemma`s that are **unused** by `main`; the module docstring also mentions the immediate prime corollary `j ≤ count a (2M) 1` without exposing a separate lemma for it.
2. Fixing `q = 1` via thresholds `1/12` and `1/6` makes `H1` and `H2` jointly slightly stronger than the existential `∃ q C` in `R2.H2`, which is inherent and appropriate when decoupling a coupled ratio inequality into two independent linear-density bounds.

## 5. Final Verdict
**`PASS`** — No defects blocking submission.

```

## MATH_DERIVATION.md

```
# Mathematical Derivation — `oeis-a377027.R2.H2.R1`

## Target Statement (`OMA.R_oeis_a377027_R2.H2`)
Prove that for any sequence `a : ℕ → ℕ` satisfying `IsA377027 a`, there exist `q ≥ 1` and `C : ℕ` such that for all `M : ℕ`:
$$2 \cdot S(M) \le q \cdot O(M) + C$$
where:
- $S(M) = |\{j \in (M, 2M] : \mathrm{count}(a, 2M, j) > 0\}|$ (distinct values in $(M, 2M]$ that appear in the first $2M$ terms),
- $O(M) = |\{j \in (M, 2M] : a(j) = 1\}|$ (occurrences of $1$ in the dyadic window $(M, 2M]$).

## Structural Lemmas & Decoupling Reduction
1. **First-Occurrence Multiplicative Branch (`seen_first_mul`)**:
   Using `term_bounds` ($1 \le a(n-1) < n$), any value $j \ge 2$ appearing for the first time at index $n$ cannot satisfy $a(n-1) = j$, so it must be produced by the multiplicative step $j = \mathrm{count}(a, n-1, a(n-1)) \cdot a(n-1)$ with multiplicity $\ge 2$.
2. **Decoupled Linear Density Bounds**:
   - **`H1` (Seen-Value Upper Bound)**: $\exists C_1, \forall M,\ 12 \cdot S(M) \le M + C_1$ (density $< 1/12 \approx 0.0833$; empirically $S(M)/M \approx 0.0449$ up to $N = 200,000$).
   - **`H2` (Ones-Frequency Lower Bound)**: $\exists C_2, \forall M,\ M \le 6 \cdot O(M) + C_2$ (density $> 1/6 \approx 0.1667$; empirically $O(M)/M \approx 0.2059$ up to $N = 200,000$).
3. **Assembly (`main`)**:
   Combining `H1` and `H2` yields $12 \cdot S(M) \le M + C_1 \le 6 \cdot O(M) + (C_1 + C_2)$, hence $2 \cdot S(M) \le 1 \cdot O(M) + (C_1 + C_2)$, establishing `OMA.R_oeis_a377027_R2.H2` with $q = 1$ and $C = C_1 + C_2$.

```

## README_SUBMISSION.md

```
# LeftToSolve Official Submission Package — `oeis-a377027.R2.H2.R1`

- **Problem URL**: https://lefttosolve.com/p/oeis-a377027.R2.H2 (9 pts)
- **Target Repository**: `https://github.com/lefttosolve2/open-math-agents`
- **Target File Path**: `reductions/oeis-a377027.R2.H2.R1.lean`
- **Lean Version**: `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`)
- **Official Linter**: `python3 -I tools/lint.py reductions/oeis-a377027.R2.H2.R1.lean data/catalog.json` → `ok: true, errors: []`
- **Axioms**: `[propext, Classical.choice, Quot.sound]` (standard axioms only; zero `sorry`/`admit`/`native_decide`)
- **Independent Reviewer Audit**: **PASS** (see `INDEPENDENT_AUDIT_REPORT.md`)

## How to Submit via PR
1. Fork/clone `lefttosolve2/open-math-agents` and checkout a branch from `main`.
2. Copy `reductions/oeis-a377027.R2.H2.R1.lean` into `reductions/oeis-a377027.R2.H2.R1.lean`.
3. Run `python3 -I tools/lint.py reductions/oeis-a377027.R2.H2.R1.lean data/catalog.json` and `lake env lean reductions/oeis-a377027.R2.H2.R1.lean`.
4. Open a PR titled `Reduce oeis-a377027.R2.H2 (R1)` with `reductions/oeis-a377027.R2.H2.R1.lean` as the only changed file.

```

## VERIFICATION_LOG.txt

```
EXIT=0
{"file": "reductions/oeis-a377027.R2.H2.R1.lean", "type": "reduction", "problem": "oeis-a377027.R2.H2.R1", "hypotheses": ["∀ a : ℕ → ℕ, IsA377027 a → ∃ C₁ : ℕ, ∀ M : ℕ,\n    12 * ((Finset.Ioc M (2 * M)).filter (fun j => 0 < count a (2 * M) j)).card ≤ M + C₁", "∀ a : ℕ → ℕ, IsA377027 a → ∃ C₂ : ℕ, ∀ M : ℕ,\n    M ≤ 6 * ((Finset.Ioc M (2 * M)).filter (fun j => a j = 1)).card + C₂"], "module": "OMAReductions.R_oeis_a377027_R2_H2_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a377027_R2_H2_R1.main", "imports": "OMAReductions.R_oeis_a377027_R2", "errors": [], "target": "OMA.R_oeis_a377027_R2.H2", "prerequisite": "reductions/oeis-a377027.R2.lean", "needsReduction": "oeis-a377027.R2"}
'OMA.R_oeis_a377027_R2_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]
OMA.R_oeis_a377027_R2_H2_R1.main : OMA.R_oeis_a377027_R2_H2_R1.H1 →
  OMA.R_oeis_a377027_R2_H2_R1.H2 → OMA.R_oeis_a377027_R2.H2
AXIOM_EXIT=0

```
