# LeftToSolve Original Value 02 — Blocked / Open Core Log

1. **`Erdos340.erdos_340.variants._33_mem_sub.R2.H2` (16 pts)** — Open core of Erdős Problem 340 (whether 33 is a difference of two terms in the Mian–Chowla greedy Sidon sequence beyond initial prefix). Verified 6,119 terms with no hit; no proof in literature.
2. **`Erdos535.erdos_535.variants.sunflower_strong.R2.H1` (25 pts)** — Open core of Erdős Problem 535 strong sunflower variant after eliminating laminar spectral points.
3. **`mo-157366.R1.H2` (22 pts)** — Equivalent to open MathOverflow #202316 (*Small quotients of smooth numbers*: `v ≤ (2^M)^k (u - v)` for coprime `u, v | primorial' M`, `2^M < v < u`). Heuristically true for `k = 2` (`δ_M ≈ 3^{-M}`, verified exact through `M = 26`, matching Elkies through `M = 36`), unimplied by `abc` or Baker/Matveev linear forms in logarithms.

---

## Problem #9: `mse-3099983.R1.H1` (21 pts) — 5×5 Square-Additive Sets / Normalized 4×4 Rational Grid
- **Status**: **GENUINELY OPEN & BLOCKED** (no 5×5 square-additive set is known; no non-existence proof is known).
- **Literature & Known Bounds**:
  - Origin: IBM Ponder This (Jan 2019, Thomas Egense) & Math.SE #3099983 (0 answers). Best known grids are 71–76 primitive 4×6 grids (Egense / Uoti Urpala) and two 5×5 near-misses with 24/25 squares (Oleg567).
  - Best exhaustive bound: Uoti Urpala proved no 5×5 SAS has two elements in the same set within gap `< 4 × 10^9`.
  - Under Bombieri–Lang (Caporaso–Harris–Mazur 1997; Dujella–Elsholtz 2013), for `|A| ≥ 4`, `|B|` is uniformly bounded by an absolute constant.
- **Our Algebraic & Computational Progress**:
  - Fixing 4 rows `X` defines a smooth complete intersection of 4 quadrics in `ℙ^5` of **genus 17** (`g(C_k) = 2^{k-2}(k-3) + 1`), so unlike 3×N (genus 1 / elliptic curves), no direct positive-rank elliptic curve generates a 5×5 grid.
  - Symmetric case `X = Y` reduces via Pell parametrization `a(t) = (t^2 - 2t + 2)/(t^2 - 2)` to a **5-clique** `(w_1,...,w_5)` with `w_i^2 + w_j^2 = 2 w_{ij}^2` (all prime factors `≡ ±1 mod 8`); searched `w_i ≤ 5000` (6 primitive 3-cliques, 0 4-cliques).
  - High-speed C++ searches (`g++ -O3`): exhaustive `a_i ≤ 5×10^5` (`min|T|=4`), `a_i ≤ 10^6` (`min|T|=5`), smooth multiples `L | a_i` up to `1.386 × 10^9`, Pythagorean `K_{4,4}` up to `10^6`, symmetric `q ≤ 50,000` → found **10+ verified 4×4 grids**, **0** 4×5 or 5×5 grids.
  - Why no artificial `R1` reduction was forced: `lint.py` mandates 2–4 hypotheses, and forcing a trivial 2nd hypothesis on an existential open problem would be rejected in official PR review.
