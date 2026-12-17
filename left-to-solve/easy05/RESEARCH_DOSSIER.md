# Easy 05 (#41–#50) Mathematical & Computational Research Dossier

This dossier summarizes the deep computational experiments, literature audits, and mathematical obstruction analyses conducted across the Easy 05 campaign—specifically documenting why the remaining open cores of **#45, #47, #48, and #50** represent genuine open research frontiers beyond unconditional Lean closure today.

---

## 1. `#45 oeis-a006018` — Finite-Band Periodicity of `C(a, j)`

- **Deliverable**: `reductions/oeis-a006018.R1.H1.R1.lean` (reduces untouched `R1.H1` via `rows_pair` + `period_of_band` to base band `H1` + inductive step `H2`).
- **Computational Verification (C++)**:
  - Verified `C(a, j)` for `a = 0..80`, `j = 0..5,000,000`.
  - Confirmed `R1.H2.R1.H1` holds for all `k = 2..10`.
  - Discovered a critical transient trap at row `a = 70`: stabilization occurs only at `stab_J = 580,131`, with eventual period `942,480` and `limsup = 35 < 36`. Similarly, row `a = 56` has `limsup = 29` and period `1,624`.
- **Complete-Resolution Obstruction**:
  - A purely asymptotic induction `band(k) → band(k+1)` admits explicit finite-prefix counterexamples: `seed_end` parity traps persistent `+1` escape defects at residues `r = 0` and `r = 6`.
  - Closing `H2` unconditionally requires a global transient-to-asymptotic charge-balance theorem anchored at `j = 0`—an open problem since Hennessey (`arXiv:2401.07943`).

---

## 2. `#47 oeis-a205510` — Consecutive Primes at Binary Hamming Distance 1

- **Deliverables**:
  - `reductions/oeis-a205510.R3.lean` (uncontested root reduction generalizing `R1`/`R2` from fixed twin primes `k = 1` to arbitrary single-bit flips `2^k`, `k ≥ 1`).
  - `proofs/oeis-a205510.R3.H2.lean` (**zero-sorry full proof** of `∀ p k, (p / 2^k) % 2 = 0 → binaryHammingDistance p (p + 2^k) = 1`).
- **Computational Verification (C++, `p_n ≤ 10^7`)**:
  - `95,819 / 664,579` (`14.4180%`) consecutive prime pairs have binary Hamming distance 1.
  - Bit-position breakdown (`p_{n+1} - p_n = 2^k`):
    - `k = 1` (twin primes): `29,482` (`30.77%`)
    - `k = 2`: `29,195` (`30.47%`)
    - `k = 3`: `21,162` (`22.09%`)
    - `k = 4`: `12,509` (`13.06%`)
    - `k = 5`: `3,194` (`3.33%`)
    - `k = 6`: `276` (`0.29%`)
- **Complete-Resolution Obstruction**:
  - Infinitely many consecutive primes with `p_{n+1} - p_n = 2^k` and `(p_n / 2^k) % 2 = 0` is strictly weaker than Twin Primes, yet **still completely beyond Maynard–Tao / Polymath8b / Banks–Freiberg–Turnage-Butterbaugh**: no admissible `k`-tuple (`k ≥ 3`) can have all pairwise differences equal to powers of 2, because `{h, h + 2^a, h + 2^{a+1}}` always covers all three residue classes modulo 3.

---

## 3. `#48 oeis-a400000` — City Building Sequence Linear Sum Bound

- **Deliverable**: `reductions/oeis-a400000.R1.H2.R1.lean` (targets untouched `R1.H2`; proves visibility monotonicity, `IsLeast {h | V(a, n, h) ≤ h} (a n)`, strong-induction uniqueness `cityBuildingSeq_unique`, `a n ≤ n`, `1 ≤ a n` for `n ≥ 1`, base values `a 0 = 0, a 1 = 1, a 2 = 1`, and amortized potential telescoping; reduces `R1.H2` without weakening to `H1` + amortized potential `H2`).
- **Computational Verification (C++, `n = 0..1,000,000`, `18.872 s`)**:
  - `S(10^6) / 10^6 = 2.9314830`
  - Peak average ratio up to `10^6`: `2.9318172` at `n = 508,633`
  - Maximum height up to `10^6`: `max a = 372` at `n = 827,153`
- **Literature & Complete-Resolution Obstruction**:
  - Jeff Sponaugle verified up to `10^{14}` (`S(10^{14}) / 10^{14} ≈ 2.9350952`).
  - Mark Kim (Zenodo `24009232`, Nov 6, 2026) and `patel.codes` (Nov 25, 2026, Lean-verified `S(N) ≤ 100 N (⌊log_3 N⌋ + 2)`) establish the best unconditional upper bound in the literature.
  - **No unconditional `O(1)` linear bound `S(N) ≤ C · N` is currently proved anywhere in the literature.**

---

## 4. `#50 oeis-a401145` — Prime Sum-Plus-Product Partitions

- **Deliverables**:
  - `reductions/oeis-a401145.R1.H2.R1.lean` (targets untouched `R1.H2` for even `n ≥ 4`, eliminates `Finset ℕ` via 2-part witnesses `{a, n-a}`, discharges `2n-1` and `3n-4` prime cases inside `main`, splits into `H1` (`4 ≤ n ≤ 200`) + tail `H2`).
  - `proofs/oeis-a401145.R1.H2.R1.H1.lean` (**zero-sorry full proof** of all 99 even cases `4 ≤ n ≤ 200`).
- **Computational Verification (C++, `n = 3..1,000,000`)**:
  - `0` failures across all `999,998` integers; every single `n` admits a 2-part witness `{a, n - a}` with `n + a(n - a)` prime.
  - `max min_a(n) = 279` (attained at `n = 268,328`), `avg min_a = 9.178`.
  - `a = 1` solves `14.89%` of cases; `a ∈ {1, 2, 3}` solves `35.03%`.
- **Complete-Resolution Obstruction**:
  - Every partition `s` except `{1, n - 1}` forces `p = n + ∏ s > 2n`, so Bertrand's postulate and Baker–Harman–Pintz short-interval prime theorems in `(n, 2n)` cannot apply.
  - Finding primes `p > 2n` of the form `n + a(n - a)` or `n + ∏ s` runs directly into open shifted-prime smoothness + additive factorization / quadratic Bunyakovsky barriers.

---

## 5. Summary of Earlier Solved & Disproved Milestones (#41–#44, #46, #49)

- **#41 `oeis-a394752`**: Verified reduction `R1.H2.R1` isolating the core structural hypothesis.
- **#42 `oeis-a345257`**: Verified reduction `R1.H3.R1` decomposing the remaining branch.
- **#43 `oeis-a363381`**: Verified reduction `R2.H2.R1` completing the full Klein four-group `V_4` determinant elimination.
- **#44 `oeis-a249565`**: Verified root reduction `R1` + **zero-sorry full proof** `R1.H1` (Fekete subadditivity on the `(4, 8^2)` lattice).
- **#46 `oeis-a082991`**: Verified reduction `R1.H2.R1` + **zero-sorry full proof** `R1.H2.R1.H1` (period-transfer theorem).
- **#49 `OeisA93818.conjecture`**: **Zero-sorry step disproof** of `R1.H2` (`p = 14`, proving `2 ∤ (harmonic n).num.natAbs` for all `n ≥ 1`) + official False-Step Review Report.
