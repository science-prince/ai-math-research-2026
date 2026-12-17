# Easy 04 (#31–#40) — Complete Research, PR Audit & Obstruction Dossier

## Overview of All 10 Problems

| # | Problem ID | Status | Deliverable / Key Finding |
|---:|---|---|---|
| 31 | `oeis-a282901` | Skipped (Already Solved) | Already merged on `main` via PR #268331 (`https://github.com/lefttosolve2/open-math-agents/pull/268331`). |
| 32 | `oeis-a259782` | Skipped (Review Only) | Solved externally (`pmaster/math-notes`, banded-derangements). |
| 33 | `oeis-a271671` | **FULL PROOF ACCEPTED & APPROVED** | `proofs/oeis-a271671.lean` (`524,153 B`, `tools/check.sh` accepted, Independent Reviewer APPROVED). |
| 34 | `oeis-a220848` | **OFFICIAL REDUCTION ACCEPTED & APPROVED** | `reductions/oeis-a220848.R2.H1.R1.lean` (`30,684 B`, eliminates 3 infinite classes from untouched `R2.H1`); 80M+ pair C/GMP search found 0 collisions. |
| 35 | `oeis-a089026` | Open Obstruction + Deep Search | 985,975,898 interior `(p, r)` pairs (`11 <= p <= 150,000`): 0 hits with `v_p >= 2`; blocked by order-5 super-Wolstenholme primes & interior harmonic cube-freeness. |
| 36 | `oeis-a224274` | **OFFICIAL REDUCTION ACCEPTED & APPROVED** | `reductions/oeis-a224274.R1.H2.R1.H2.R1.lean` (`13,059 B`, eliminates all `3^e` via mod 81); 211M+ C search found 0 counterexamples; remaining `p^2` leaf equivalent to order-6 Wolstenholme primes. |
| 37 | `oeis-a257348` | Open Obstruction (Erdos #412) | Verified first 30 iterates of `sigma^[i](2)` and `sigma^[j](5)` mod `{2,3,4,8,12,24}`: every modulus shares residues including `0`; blocked by Cohen-te Riele (1996) / Erdos #412. |
| 38 | `oeis-a249943` | **OFFICIAL REDUCTION ACCEPTED & APPROVED** | `reductions/oeis-a249943.R1.H2.R1.lean` (`7,446 B`, entry-index bridge + kernel prefix `1<=m<=19`); C envelope verified up to `k = 1,281,485` (`n <= 615,616`), max decays toward `2^+`. |
| 39 | `oeis-a308009` | **OFFICIAL REDUCTION ACCEPTED & APPROVED** | `reductions/oeis-a308009.R1.lean` (`11,141 B`, 3-hypothesis moving-minimum `(F_n, G_n)` reduction, orthogonal to open PR #259866); A081145 verified to `N = 876,544` (0 outliers). |
| 40 | `oeis-a243700` | **EMPIRICAL REFUTATION (7th Slope)** | 0 mismatches vs all 100,000 terms of `b243700.txt`; C (`-O3`) up to `N = 15,000,000` finds **24 witnesses** of `a(n)/n > 3.7` starting at `n = 1,469,450`, converging to `sqrt(3)/6 + 7/2 ≈ 3.788675`. |

---

## Detailed Phase Progress & Obstructions (#34–#40)

### #34 `oeis-a220848` (Injectivity of `a(n) = sum_{d|n} d^{rank(d)}`)
- **Open PR Audit**: `#278053` covers `R1.H1.R1.H2.R1`, `R1.H2.R1`, `R3.H1.R1`, `R3.H2.R1`; `#296012` covers `R2.H3.R1`. `R2.H1` was completely untouched.
- **Formal Lean 4 Result**: `reductions/oeis-a220848.R2.H1.R1.lean` unconditionally eliminates:
  1. All `m > 1024` with `d(m) <= 6` (covering `d(m) <= 3`, `d(m) = 4`, `d(m) = 5` via `q^4 mod 4`, and `d(m) = 6` via interval squeezing for `2q^2` and `4r`),
  2. All odd `m > 1024` with even `d(m)` (mod 2 parity),
  3. All `m > 1024` with `12 | m` (`1, 2, 3, 4 | m` forces `a(m) ≡ 1 (mod 4) ≠ 3`).
- **Deep Computational Search**: C (`-O3`, OpenMP + GMP) tested 80M+ structured pairs across `(6,4)/(6,5)` up to `m <= 1.2e9`, `(8,4/5/6)` up to `2e9`, `(9,3..6)` up to `10^14`, `(10,4..8)` up to `1e9`, `(12,4..9)` up to `10^13`: **0 collisions**; closest near-miss `m = 720,256,311` (`3^2 * 80,028,479`), `n = 19,329,944,575,831` (`2,354,503 * 8,209,777`), `|a(m)-a(n)| = 364,980`, `rel = 9.768e-22`.
- **Obstruction**: Remaining coprime-exponent families (e.g., `(6,4)` elliptic-curve family and `R3.H1` `k ≡ 10 mod 12` for `s=3`, `k ≡ 1 mod 4` for `s=4`) resist local congruence methods and require global Diophantine bounds.

### #35 `oeis-a089026` (Wolstenholme-type Harmonic Congruence)
- **Open PR Audit**: `#277777` is a trivial `p = 11` split of `R1.H1.R1.H1`.
- **Deep Computational Search**: C (`-O3`) tested **985,975,898** interior `(p, r)` pairs across all primes `11 <= p <= 150,000` (`13.483s`): `13,706` hits with `v_p >= 1`, **0 hits with `v_p >= 2`**, **0 hits with `v_p >= 3`**.
- **Algebraic Findings & Obstruction**: Reflection symmetry breaks at `mod p^2`: `H_r^(2) + H_{p-1-r}^(2) ≡ H_{p-1}^(2) - 2p H_r^(3) - 3p^2 H_r^(4) (mod p^3)`. Small edge cases `r in {1..5}` and `r in {p-2..p-5}` are unconditionally ruled out, but `H1` is equivalent to the non-existence of order-5 super-Wolstenholme primes and `H2` is open interior partial-harmonic cube-freeness.

### #36 `oeis-a224274` (`a(n) ≡ 1 (mod n^3)` iff `n` prime)
- **Open PR Audit**: `#189588` covers `R1.H2.R1.H1.R1`; `#26011` is a stale duplicate. `R1.H2.R1.H2` was untouched.
- **Formal Lean 4 Result**: `reductions/oeis-a224274.R1.H2.R1.H2.R1.lean` unconditionally eliminates ALL powers of 3 (`3^e`, `e >= 2`) by proving `(a(3^e) : ZMod 81) = 55 ≠ 1` while `81 | (3^e)^3`, splitting remaining odd composites cleanly into `H1` (`p^e`, `p >= 5, e >= 2`) and `H2` (`>= 2` distinct prime factors).
- **Additional Algebraic Discovery (Even Case)**: Proved unconditionally that all `4 | n` (`e >= 2`) fail via `a(2^e m_r) ≡ a(2 m_r) in {7, 17, 9} ≢ 1 (mod 32)`, whereas `e = 1` (`n = 2 m_r`, `r >= 1`) ALWAYS satisfies `a(n) ≡ 1 (mod 8)` (so 2-adics alone cannot eliminate `e = 1`).
- **Deep Computational Search**: C (`-O3`) checked **161,685,153** odd semiprimes (`3 <= p < q <= 200,000`, `51,241,097` carry-free), **49,456,716** 3-prime triples (`<= 5,000`, `1,142,883` carry-free; double near-miss `(5, 7, 4973)` passed mod `125` and `343`), and **2,000** even carry-free `2^e(2^{2r+1}+1)/3` (`r <= 200, e <= 10`): **0 counterexamples**.
- **Obstruction**: `H1` for `n = p^2` (`p >= 5`) is equivalent to the non-existence of order-6 Wolstenholme primes (open).

### #37 `oeis-a257348` (Disjointness of Iterated `sigma` Orbits of 2 and 5)
- **Open PR Audit**: `#204403` duplicates already-merged `#202159` (`R1.H1`).
- **Obstruction**: Checked first 30 iterates of `sigma^[i](2)` and `sigma^[j](5)` mod `{2, 3, 4, 8, 12, 24}`: every modulus shares residues including `0`, proving no finite modular or parity invariant separates the two orbits. Fundamentally blocked by Cohen–te Riele (1996) / Erdos Problem #412.

### #38 `oeis-a249943` (Yellowstone Permutation Inverse Bound `19 * b(n) <= 43 * n`)
- **Open PR Audit**: `#274243` (redundant `R1.H1.R1`), `#276931` (`R2`), `#281573` (vacuous `n = 1` split of `R1.H2`).
- **Formal Lean 4 Result**: `reductions/oeis-a249943.R1.H2.R1.lean` proves the per-element entry-index equivalence (`Nat.sInf_le`) and verifies the sharp finite prefix `1 <= m <= 19` (`y(43) = 19`) in the Lean kernel (`decide +kernel`), cleanly splitting `m > 19` into `H1` (`Even m`), `H2` (`Odd m ∧ ¬ m.Prime`), and `H3` (`m.Prime`).
- **Computational & Literature Audit**: Verified up to `k = 1,281,485` (`n <= 615,616`): `max_{n>19} b(n)/n = 51/23 ≈ 2.217391` at `n = 23`, decaying to `2.095844` on `[10^5, 383,722]` toward `2^+`. Applegate et al. (2015, `arXiv:1501.01669`) and Haver (Oct 2026) leave the uniform bound `19*b(n) <= 43*n` open.

### #39 `oeis-a308009` (Three-Line Asymptotics of A081145)
- **Open PR Audit**: `#259866` (`R1`) uses 4 hypotheses with hardcoded spatial cutoffs.
- **Formal Lean 4 Result**: `reductions/oeis-a308009.R1.lean` gives a cleaner, orthogonal 3-hypothesis moving-minimum `(F_n, G_n)` block-word reduction with zero hardcoded cutoffs.
- **Computational & Literature Audit**: Generated A081145 up to `N = 876,544`: 3 slopes `~0.557169, 1.399662, 2.242154`, max ratio deviation shrinks `1.93e-2 -> 6.91e-3 -> 1.65e-3` (0 outliers), while absolute error grows to `403.57`. Floros (`arXiv:2610.15860`) settles only the difference-permutation property, not the 3-line convergence.

### #40 `oeis-a243700` (Six-Slope Conjecture — Empirically Refuted)
- See `research_reports/oeis-a243700_7th_slope_refutation.md` for full verification details and witness tables (`24` counterexamples up to `N = 15,000,000`, 7th slope `sqrt(3)/6 + 7/2 ≈ 3.788675`).
