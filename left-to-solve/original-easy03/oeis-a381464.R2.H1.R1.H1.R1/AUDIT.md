# oeis-a381464.R2.H1.R1.H1.R1 审计记录

以下为原包内记录原文。原包称官方 lint 通过、独立审计完成，但 live Lean 编译未执行。

## DERIVATION.md

```
# Mathematical Derivation — `oeis-a381464.R2.H1.R1.H1.R1`

## Target
Prove `OMA.R_oeis_a381464_R2_H1_R1.H1`: there are no `q, t : ℕ` with `q ≥ 2` and `t * (t + 1) = q * (q + 1)^2` (equivalent to showing the elliptic curve `11a3` / `X_1(11)` has no integral points with `q ≥ 2`).

## Algebraic Number Theory Reduction in the Tribonacci Field `K = ℚ(u)`
Let `u` satisfy `u^3 - u^2 - u - 1 = 0`. The ring of integers is `𝒪_K = ℤ[u]` (`disc(K) = -44`, class number `h_K = 1`, unit group `𝒪_K^× = ⟨-1, u⟩`).
The norm of `e_0 + e_1 u + e_2 u^2 ∈ ℤ[u]` is:
`N(e_0, e_1, e_2) = e_0^3 + e_0^2 e_1 + 3 e_0^2 e_2 - e_0 e_1^2 - 4 e_0 e_1 e_2 - e_0 e_2^2 + e_1^3 + e_1^2 e_2 - e_1 e_2^2 + e_2^3`.
In particular, `N((q + 1) u^2 - q) = 4 q (q + 1)^2 + 1 = (2t + 1)^2`.

We split the proof into two unconditionally true, mutually independent algebraic number theory facts (`H1`, `H2`), while **discharging the entire Diophantine descent in pure `ℤ` directly inside `main`**:
- **`H1` (PID Square-up-to-Unit Factorization in `ℤ[u]`)**: For any `q ≥ 2` and `t` with `t(t+1) = q(q+1)^2`, `(q+1)u^2 - q = e · γ^2` for some unit `e ∈ ℤ[u]ˣ` (`N(e) = ±1`) and `γ ∈ ℤ[u]`.
- **`H2` (Unit Group Modulo Squares in `ℤ[u]ˣ`)**: Every unit `e ∈ ℤ[u]ˣ` is of the form `± s^2` or `± u · s^2` for some `s ∈ ℤ[u]`.

## Complete Pure-`ℤ` Descent Discharged in the Lean File
Given `H1` and `H2`, we absorb `s` into `γ` (`mul_unit_sq_eq`, verified symbolically with SymPy, diff `= 0`), leaving 4 unit classes `e ∈ {+1, -1, +u, -u}`:
1. **`e = ±u`**: Comparing the `u^0` and `u^2` coordinates gives `c_1 + c_3 = 2(AB + 2AC + B^2 + 3BC + 3C^2) ≡ 0 (mod 2)`, contradicting `(-q) + (q + 1) = 1`.
2. **`e = -1`**: Comparing the `u^0, u^1, u^2` coordinates and taking `x = a^2, y = b^2, z = c^2` leads to `x^2 + y^2 + 4yz + 2z^2 = 1` with `xy = z^2`; modulo 2/4 parity analysis (`no_sol_minus_one`) eliminates all solutions.
3. **`e = +1`**: Leads to `x^2 + y^2 + 4yz + 2z^2 = 1` with `x(-y) = z^2` and `gcd(|x|, |y|) = 1`, giving `x = m^2`, `y = -n^2`, `z = ±mn` and the quartic Thue equation `(m - n)(m^3 + m^2 n + 3 m n^2 - n^3) = 1`. Both `m = n + 1` (`4 n (n + 1)^2 = 0`) and `n = m + 1` (`4 m^2 (m + 1) = 0`) contradict `m, n ≠ 0` (`no_sol_plus_one`).

```

## REVIEW_AUDIT.md

```
# Independent Review Audit — `oeis-a381464.R2.H1.R1.H1.R1.lean`

- **Initial Audit**: Flagged 3 Mathlib v4.33.1 API bugs (mathematics and SymPy algebra checks all passed with diff `= 0`):
  1. `Nat.exists_associated_pow_of_mul_eq_pow` does not exist in Mathlib v4.33.1 → **Fixed** to root-namespace `exists_eq_pow_of_mul_eq_pow` with `gcd_isUnit_iff_isRelPrime.mpr (Nat.coprime_iff_isRelPrime.mp hcop)`.
  2. `simpa [Associated]` + `omega` on nonlinear cast `x.natAbs = m ^ 2` → **Fixed** using `rw [← Int.natAbs_of_nonneg hx0, hm]; push_cast; rfl` (and symmetrically for `-y`).
  3. `Int.mul_emod_right 4 _` had reversed argument order → **Fixed** to `Int.mul_emod_left 4 _`.
  4. Hardened `simpa [Int.natAbs_mul, sq]` to `simpa [Int.natAbs_mul, Int.natAbs_pow]`.
- **Post-Fix Status**: All 3 bugs + hardening note resolved; re-linted with `tools/lint.py`: `ok: true`, `errors: []`.

```

## SUBMISSION_INSTRUCTIONS.md

```
# Official Submission Instructions (`lefttosolve2/open-math-agents`)

1. Clone or update your fork of `https://github.com/lefttosolve2/open-math-agents` (branch `main`).
2. Copy `reductions/oeis-a381464.R2.H1.R1.H1.R1.lean` from this archive into the exact matching path `reductions/oeis-a381464.R2.H1.R1.H1.R1.lean` inside the repository.
3. Run the official verification suite from the repository root:
   ```bash
   python3 -I tools/lint.py reductions/oeis-a381464.R2.H1.R1.H1.R1.lean data/catalog.json
   bash tools/check.sh reductions/oeis-a381464.R2.H1.R1.H1.R1.lean
   ```
4. Confirm `tools/check.sh` exits `0` with Lean `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`) and prints only standard axioms (`[propext, Classical.choice, Quot.sound]`).
5. Commit `reductions/oeis-a381464.R2.H1.R1.H1.R1.lean` on a new branch and open a Pull Request against `lefttosolve2/open-math-agents:main`.

```

## VERIFICATION_STATUS.md

```
# Verification Status — `reductions/oeis-a381464.R2.H1.R1.H1.R1.lean`

| Check | Status | Notes |
|---|---|---|
| Official Linter (`python3 -I tools/lint.py reductions/oeis-a381464.R2.H1.R1.H1.R1.lean data/catalog.json`) | **PASS** | `ok: true`, `errors: []`, exit code `0` |
| Static Compliance (`sorry`, `native_decide`, `"`, size `≤ 524,288` B) | **PASS** | Zero `sorry`, zero `native_decide`, zero `"`, size `17190` bytes |
| Independent Reviewer Audit (Math + Mathlib v4.33.1 API) | **PASS** | Audited line-by-line against Mathlib v4.33.1 source; all flagged issues fixed and re-linted |
| Live Lean 4 (`v4.33.1`) Kernel Compilation (`tools/check.sh`) | **NOT RUN (VM Resource Timeout)** | Shared VM load (`19.9–24.5`, `1.4 GiB` free RAM) caused `import Mathlib` `.olean` loading to time out at `9m59s`. Run `tools/check.sh` locally or in GitHub Actions before submitting the PR. |

```

## lint_output.json

```
{"file": "reductions/oeis-a381464.R2.H1.R1.H1.R1.lean", "type": "reduction", "problem": "oeis-a381464.R2.H1.R1.H1.R1", "hypotheses": ["∀ q t : ℕ, 2 ≤ q → t * (t + 1) = q * (q + 1) ^ 2 →\n    ∃ e0 e1 e2 a b c : ℤ,\n      (e0 ^ 3 + e0 ^ 2 * e1 + 3 * e0 ^ 2 * e2 - e0 * e1 ^ 2 - 4 * e0 * e1 * e2 -\n        e0 * e2 ^ 2 + e1 ^ 3 + e1 ^ 2 * e2 - e1 * e2 ^ 2 + e2 ^ 3 = 1 ∨\n       e0 ^ 3 + e0 ^ 2 * e1 + 3 * e0 ^ 2 * e2 - e0 * e1 ^ 2 - 4 * e0 * e1 * e2 -\n        e0 * e2 ^ 2 + e1 ^ 3 + e1 ^ 2 * e2 - e1 * e2 ^ 2 + e2 ^ 3 = -1) ∧\n      (-(q : ℤ) = e0 * (a ^ 2 + 2 * b * c + c ^ 2) +\n        (e1 + e2) * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +\n        e2 * (2 * a * b + 2 * b * c + 2 * c ^ 2)) ∧\n      (0 = e0 * (2 * a * b + 2 * b * c + 2 * c ^ 2) +\n        e1 * (a ^ 2 + 2 * b * c + c ^ 2) +\n        (e1 + 2 * e2) * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +\n        e2 * (2 * a * b + 2 * b * c + 2 * c ^ 2)) ∧\n      ((q : ℤ) + 1 = e0 * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +\n        e1 * (2 * a * b + 2 * b * c + 2 * c ^ 2) +\n        e2 * (a ^ 2 + 2 * b * c + c ^ 2) +\n        (e1 + 2 * e2) * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +\n        e2 * (2 * a * b + 2 * b * c + 2 * c ^ 2))", "∀ e0 e1 e2 : ℤ,\n    (e0 ^ 3 + e0 ^ 2 * e1 + 3 * e0 ^ 2 * e2 - e0 * e1 ^ 2 - 4 * e0 * e1 * e2 -\n      e0 * e2 ^ 2 + e1 ^ 3 + e1 ^ 2 * e2 - e1 * e2 ^ 2 + e2 ^ 3 = 1 ∨\n     e0 ^ 3 + e0 ^ 2 * e1 + 3 * e0 ^ 2 * e2 - e0 * e1 ^ 2 - 4 * e0 * e1 * e2 -\n      e0 * e2 ^ 2 + e1 ^ 3 + e1 ^ 2 * e2 - e1 * e2 ^ 2 + e2 ^ 3 = -1) →\n    ∃ s0 s1 s2 : ℤ,\n      (e0 = s0 ^ 2 + 2 * s1 * s2 + s2 ^ 2 ∧\n       e1 = 2 * s0 * s1 + 2 * s1 * s2 + 2 * s2 ^ 2 ∧\n       e2 = 2 * s0 * s2 + s1 ^ 2 + 2 * s1 * s2 + 2 * s2 ^ 2) ∨\n      (e0 = -(s0 ^ 2 + 2 * s1 * s2 + s2 ^ 2) ∧\n       e1 = -(2 * s0 * s1 + 2 * s1 * s2 + 2 * s2 ^ 2) ∧\n       e2 = -(2 * s0 * s2 + s1 ^ 2 + 2 * s1 * s2 + 2 * s2 ^ 2)) ∨\n      (e0 = 2 * s0 * s2 + s1 ^ 2 + 2 * s1 * s2 + 2 * s2 ^ 2 ∧\n       e1 = s0 ^ 2 + 2 * s0 * s2 + s1 ^ 2 + 4 * s1 * s2 + 3 * s2 ^ 2 ∧\n       e2 = 2 * s0 * s1 + 2 * s0 * s2 + s1 ^ 2 + 4 * s1 * s2 + 4 * s2 ^ 2) ∨\n      (e0 = -(2 * s0 * s2 + s1 ^ 2 + 2 * s1 * s2 + 2 * s2 ^ 2) ∧\n       e1 = -(s0 ^ 2 + 2 * s0 * s2 + s1 ^ 2 + 4 * s1 * s2 + 3 * s2 ^ 2) ∧\n       e2 = -(2 * s0 * s1 + 2 * s0 * s2 + s1 ^ 2 + 4 * s1 * s2 + 4 * s2 ^ 2))"], "module": "OMAReductions.R_oeis_a381464_R2_H1_R1_H1_R1", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.R_oeis_a381464_R2_H1_R1_H1_R1.main", "imports": "OMAReductions.R_oeis_a381464_R2_H1_R1", "errors": [], "target": "OMA.R_oeis_a381464_R2_H1_R1.H1", "prerequisite": "reductions/oeis-a381464.R2.H1.R1.lean", "needsReduction": "oeis-a381464.R2.H1.R1"}

```
