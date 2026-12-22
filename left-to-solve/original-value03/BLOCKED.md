# BLOCKED — lefttosolve_original_value_03_20261222

Updated: 2026-12-22T17:53:00+08:00

## 1. Environment / Compilation Status — RESOLVED
- Earlier VM CPU contention (`load average: 9.72–13.70`) cleared after host recovery (`load average: 0.62`).
- Both reductions (`mo-342609.R2.H1.R1.lean` and `oeis-a236397.R1.lean`) were genuinely compiled with Lean `v4.33.1`, all compiler errors discovered during real compilation were fixed, and both now pass with `exit 0`, zero warnings, standard axioms only (`[propext, Classical.choice, Quot.sound]`), and 100% official `tools/lint.py` PASS.

## 2. Why Full Direct Proofs Remain Open
- **`mo-342609.R2.H1`**: Unanswered MathOverflow #342609 (0 answers). C++ sieve shows 0 solutions up to $u = 2 \times 10^7$. Complete proof requires ruling out arbitrarily large odd $u$ with $\omega(u) \ge 4$ satisfying Iannucci's Diophantine equation.
- **`oeis-a236397`**: Peebles's Doubling Conjecture (2013). At $n = 8$, `@ilpoli`'s weight-1056 width-9 witness implies the conjecture forces $r_3(8) \ge 528$, exceeding the best-known FunSearch lower bound $512$ (while the best-known upper bound is $1008$).
