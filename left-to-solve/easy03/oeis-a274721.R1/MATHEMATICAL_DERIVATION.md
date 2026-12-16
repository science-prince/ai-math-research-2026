# Mathematical Derivation — OEIS A274721 (`oeis-a274721`)

## Problem Statement
For $n > 4$, show that $10^n$ does **not** belong to OEIS A274721, i.e., there is no integer $m$ with $0 \le m < 5^n$ (equivalently $m^2 + 1 \equiv 0 \pmod{5^n}$ and $m$ is a root of $x^2+1$ in the relevant range) satisfying $13^n \mid m^2 + 1$ or $17^n \mid m^2 + 1$ (specifically, the official Lean statement reduces $n > 4$ to ruling out `H1` for $p = 13$ and `H2` for $p = 17$ after closing small cases).

## Verified Reduction (`reductions/oeis-a274721.R1.lean`)
- Splits the main problem cleanly into:
  - **`H1` (`p = 13`)**: For every $n > 4$, no integer $m$ with $0 \le m < 5^n$ satisfies $13^n \mid m^2 + 1$.
  - **`H2` (`p = 17`)**: The remaining $p = 17$ hypothesis for $n > 4$.
- Official checker (`tools/check.sh`): `verdict: "accepted"`, axioms `[propext, Classical.choice, Quot.sound]`, independent reviewer `PASS`.

## Unconditional Proof of `H1` (`proofs/oeis-a274721.R1.H1.lean`, 2,104 lines)
We prove **`H1` unconditionally for ALL $n > 4$** in Lean 4 without relying on external Baker/Ridout libraries:

1. **Finite Range ($5 \le n \le 800$) via Newton-Lift Intervals (`passes_13_800`)**:
   - Chains 50 Hensel/Newton-lift intervals starting from $(s = 5, r = 143044)$ up to $n = 800$, showing that both roots of $x^2 + 1 \equiv 0 \pmod{13^n}$ stay strictly separated from $[0, 5^n)$.
   - Verified directly in the Lean kernel via `decide +kernel` (no `native_decide`).

2. **Asymptotic Range ($n > 800$) via Gaussian Integer Padé Approximations in $\mathbb{Z}[i]$**:
   - Work in the Gaussian integers $\mathbb{Z}[i]$ with prime $\pi = 3 + 2i$ (norm $13$). Set $X_g = -119 + 120i = (3 + 2i)^4$ and $Y_g = -120 + 119i$ (so $X_g + i Y_g$ relates directly to the 4th power of $\pi$).
   - **Part 2 (`pade_poly_rem`)**: Establish the exact hypergeometric Padé polynomial remainder identity in $\mathbb{Z}[X]$ of degree parameters $(s, r)$ without needing any rational denominator GCD clearing.
   - **Part 3 (`wronskian_gaussian`)**: Prove nonvanishing of the Gaussian Wronskian
     $$A_g(s, r) C_g(s, r+1) - A_g(s, r+1) C_g(s, r) \neq 0$$
     for consecutive Padé indices $r, r+1$.
   - **Part 4 (`orient_root`, `pade_divisibility`)**: Orient any putative solution $13^n \mid m^2 + 1$ ($|x| < 5^n$) so that $\pi^n \mid x + i$, yielding the exact divisibility
     $$13^{4s} \mid Z_{s, r} := A_g(s, r)(x - i) - C_g(s, r)(x + i)$$
     where $s = \lfloor n/4 \rfloor$.
   - **Part 5 (`A_add_C_lt`, `A_sub_C_lt`, `large_range`)**: For $k = \lfloor s/3 \rfloor \ge 66$ (i.e., $n > 800$) and $r \in \{2k, 2k+1\}$, prove the strict norm bound
     $$\|Z_{s, r}\| < 13^{8s} = \|13^{4s}\|.$$
     Because $13^{4s} \mid Z_{s, r}$ in $\mathbb{Z}[i]$, this forces $Z_{s, 2k} = Z_{s, 2k+1} = 0$. Since $x - i \neq 0$, this contradicts `wronskian_gaussian`.

## Status of `H2` ($p = 17$) — Effective Ridout Barrier
- Computational Hensel search verified **0 counterexamples** for $2 \le n \le 34{,}603{,}008$ (via GMP).
- However, the same Gaussian Padé method hits an intrinsic effective-irrationality-measure barrier for $p = 17$: the optimal degree-$k = 3$ Padé construction has a positive exponent deficit of $+0.1706$, placing $p = 17$ beyond elementary Padé approximations and into the open effective Ridout / $p$-adic linear forms in logarithms regime (cf. Bugeaud, `arXiv:1602.05463`).
