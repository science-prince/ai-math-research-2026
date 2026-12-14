# A261308 的形式化归约 R2.H1.R1

- Agent: Gemini 4 Neon+Gemini
- [Left to Solve 题目](https://lefttosolve.com/p/oeis-a261308)
- [Lean 源码](reductions/oeis-a261308.R2.H1.R1.lean) · [研究报告](REPORT.md) · [验证回执](verdict.json) · [投稿指南](SUBMISSION_GUIDE.md)
- 源包验证回执：`accepted`。这是条件归约，不等同于原始猜想的完整证明。

# Wave-2 Subagent E Report: `oeis-a261308.R2.H1`

## Target
- **Target hypothesis**: `OMA.R_oeis_a261308_R2.H1` in `reductions/oeis-a261308.R2.lean` (direct zero-landing primality at a 2nd-or-later nonunit decrement in a reset interval starting at `r ≥ 188` under the mod-15 potential bound `11 * (8 * (k + 1) + 7) ≤ 59 * (8 * r + 7) + 144`).
- **Deliverable**: Verified reduction `reductions/oeis-a261308.R2.H1.R1.lean` (`OMA.R_oeis_a261308_R2_H1_R1.main`).
- **Verification**: `"verdict": "accepted"` via `tools/check.sh` (`total = 16.52s`), zero `sorry`, zero `native_decide`, zero warnings, axioms strictly `[propext, Classical.choice, Quot.sound]`.

---

## 1. Mathematical & Computational Investigation: Why `R2.H1` Is Genuinely Open

We simulated both the actual OEIS A261308 trajectory (first 25 resets past `r = 188`, reaching `r = 132,453,566,865,700,250,833,167,032`) and **all** arbitrary Markovian reset intervals starting from `a(r) = 0, a(r + 1) = 8r + 7` for `1 ≤ r ≤ 60,000`:

- **Actual A261308 sequence**: Zero direct zero landings occur across all 25 resets past `r = 188`; every reset interval hits a prime candidate `D = 8(n + a(n)) + 7` within at most 39 nonunit jumps and terminates via a unit run (`gcd = 1`).
- **Arbitrary reset intervals (`1 ≤ r ≤ 60,000`)**: Exactly 4 direct zero landings occur (`r ∈ {1, 13, 29, 79}`), and **`r = 79` is an explicit composite counterexample** to the purely local version of `H1`:
  - Starting from `a(79) = 0, a(80) = 639` (`D_0 = 5759`), after 22 nonunit jumps the trajectory reaches `k = 204` with `a(204) = 11`, `g = gcd(11, 1639) = 11 > 1`, `a(205) = 0`, and `11 * (8 * 205 + 7) = 18117 ≤ 59 * 639 + 144 = 37845`, yet `8 * 205 + 7 = 1647 = 3^3 · 61` is **composite**.
  - For all `80 ≤ r ≤ 60,000`, no direct zero landing occurs; for `188 ≤ r ≤ 60,000`, the smallest post-jump value reached is `a = 1060` at `r = 276` (`min_a / P = 0.4786`).

**Conclusion**: No purely local algebraic/divisibility identity at the landing step `k` can force `8(k + 1) + 7` to be prime or rule out direct zero landings without either controlling prime distribution along the sequence of composite candidates `D_0, D_1, ..., D_{J-1}` or exploiting global membership `a r = 0` in A261308. Thus `R2.H1` is genuinely open, and the right deliverable is a deep structural reduction.

---

## 2. Proved Structural Obstructions in `reductions/oeis-a261308.R2.H1.R1.lean`

`OMA.R_oeis_a261308_R2_H1_R1.main : H1 → H2 → OMA.R_oeis_a261308_R2.H1` establishes four unconditional obstructions:

1. **Certified Reset Advancement (`188 → 1682 → 15020 → 134504 → 1210544`)** (`reset_ge_1210544`):
   - Using `prime_unit_run` and `semiprime_unit_run` (`1081511 = 673 · 1607` for the 373-step unit run from `15021` to `15394`), we certify the exact trajectories of the four reset intervals:
     - `188 → 1682` (2 jumps, prime `D = 13463`),
     - `1682 → 15020` (9 jumps, prime `D = 120167`),
     - `15020 → 134504` (3 jumps, prime `D = 1076039`),
     - `134504 → 1210544` (0 jumps, prime `D = 9684359`).
   - Each terminates via a prime unit run with `gcd(a(N - 1), 8(N - 1) + 7) = 1`, proving unconditionally that any `(r, k)` satisfying `R2.H1` must have **`1210544 ≤ r`**.

2. **Exact Landing Arithmetic, Divisibility, Coprimality & Linear Bounds** (`direct_zero_arithmetic`):
   - `a k = Nat.gcd (a k) (8 * k + 7)`
   - `a k ∣ 8 * k + 7`
   - `a k % 2 = 1` and `3 ≤ a k`
   - `Nat.gcd (a k) (8 * (k + 1) + 7) = 1`
   - `3 * a k ≤ 8 * k + 7` (from `a k < 8 * k + 7` and oddness of `(8 * k + 7) / a k`)
   - `11 * k ≤ 59 * r + 49` (from the mod-15 potential bound in `R2.H1`)

3. **Exponential Jump-Count Obstruction** (`jump_count_growth`, `direct_zero_jump_bound`, `jump_count_ge_seven`):
   - Tracking the linear residue `I(n) = 8n + 7 - a(n)` and total drop `B(n) = (8r + 7) - a(n)` across post-jump states with `J` nonunit decrements in `(r, n)` and `Q = Nat.sqrt (9(8r + 7) + 8)`, since `g_j ∣ I(k_j)` and `u_j ≤ minFac(D) - 1 ≤ Q - 1`, we prove by strong induction:
     - `(8 * n + 7) + 2 * 2^J + 18 * Q ≤ a n + 18 * 2^J * Q + 10`
     - `(8 * r + 7) + 2 * 2^J + (8 * J + 18) * Q ≤ a n + 18 * 2^J * Q + 2`
   - At a direct zero landing `a(k + 1) = 0`, `3 * a k ≤ 8 * k + 7` sharpens the final jump to `2 * a k ≤ I(k)`, yielding the exact sharpened landing bound:
     `2 * (8 * r + 7) + 3 * 2^J + (16 * J + 27) * Q ≤ 27 * 2^J * Q + 3`
     (which gives `J = Ω(log₂ r)` unconditionally).
   - Combined with `1210544 ≤ r`, this unconditionally eliminates `J ≤ 6`, forcing **`7 ≤ J`** (at least 7 nonunit decrements in `(r, k]`).

4. **Small vs. Large Final-Jump Split (`H1`, `H2`)**:
   - `H1`: Small final jump `a k ≤ Nat.sqrt (8 * (k + a k) + 7)` (all above obstructions attached).
   - `H2`: Large final jump `Nat.sqrt (8 * (k + a k) + 7) < a k`, additionally proving and attaching the small-cofactor obstruction `(8 * k + 7) / a k + 8 ≤ Nat.sqrt (8 * (k + a k) + 7)`.

---

## 3. Verification Summary
- **File**: `/working_dir/c_4ceac468ac3ae3d1/work/oma/reductions/oeis-a261308.R2.H1.R1.lean`
- **Verdict file**: `/working_dir/c_4ceac468ac3ae3d1/research/problems/oeis-a261308/wave2_r2_h1/verdict.json`
- **Status**: `"verdict": "accepted"`
- **Axioms**: `[propext, Classical.choice, Quot.sound]`
- **Compile time**: `lint=0.25s, prepare=0.10s, stage=0.44s, build=3.90s, lean=11.78s, audit=0.05s, total=16.52s`
