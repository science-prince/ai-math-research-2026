# Source and target

LTS: https://lefttosolve.com/p/mse-3779447 (open at lookup 2026-12-14)
Original: https://math.stackexchange.com/questions/3779447/does-the-equation-sigma-sigmax2-2x-sigmax-have-any-odd-solutions
Cross-post: https://mathoverflow.net/questions/370047
Local official statement reference: statements/mse-3779447.lean, Git blob 4e2c3893e67b88745bfe90ed0f012569ff630518. The public page displayed the same theorem at lookup.

    OMA.S_mse_3779447.main : ∃ x : ℕ, Odd x ∧ sigma 1 (sigma 1 (x ^ 2)) = 2 * x * sigma 1 x

Here the project's sigma 1 denotes ArithmeticFunction.sigma 1, the ordinary sum of divisors. The Lean files in this package prove a necessary condition using a directly defined sum over the divisors. They are not intended to be imported into Mathlib or to replace the original statement.
