# Exact norm of the same centered cubic determinant

Partial Lean 4.33.1 formalization for `mse-3202090.R1.H2.R3.H1`. This is a bridge between two earlier actual determinant modules, not a new extrapolation or an official submission.

* `same_minor_exact_center_prefactor` identifies the literal Laurent matrix minor with the actual centered-exponential minor times the explicit half-phase column factor. It uses the exact complete signed-permutation determinant, its already checked binomial/monomial change of basis, and the exact sums of the same selected columns.
* `same_centered_minor_norm_lower` applies the archimedean lower bound to these same three centered matrices. The common integral clearing exponent `D` satisfies `b*D<a*(K*L)*L*S`, and the magnitude product of the three centered minors is at least `q^(-2D)`. The determinant itself does not change between the integral norm computation and the analytic definition. All three prefactors cancel in magnitude using their square and norm-one ratios; no complex branch claim is needed.

The theorem takes the three cubic root identities, actual abstract scalar laws, each ordinary exponential equation, and one nonzero selected minor as parameters. It does not instantiate actual real/complex roots, prove the small logarithm bounds or the global analytic contradiction, or kernel-check the full finite sweep. The exact registered leaf is separately closed by the audited paper and independent computations in this PR, not by a stock Lean replay.

```sh
set -o pipefail
python3 replay.py | lean --stdin
```

Use the original Lean 4.33.1. This replay reconstructs the exact tested stream from earlier packets, without Mathlib cache, external solver, generated axioms, or accepted diagnostics. Actual execution: EXIT 0, 33.221 seconds, 219 explicit audits (3 new exports; the remainder from reassembled dependencies), standard `propext`, `Classical.choice`, `Quot.sound` only.

* Combined input SHA-256: `04d5da8cb7a16d9fb648e463dd0a0b5839dcce242cbacf2b3166ae07be96af4c`
* New fragment SHA-256: `4860fa5173c75afa7a25de72a3f1d749bbe902e0c901e306c56ad611c97d098a`
* Raw log SHA-256: `e4052de84db8a2e34d3790cadfeecd454bb0323b9e7684da0a82208ca418b9b7`

Credit: science-prince / dot + GPT-6.2 Sol (Max).
