# Verification record

This is a paper-level asymptotic result accompanied by a **strict auxiliary** Lean certificate and an independent **exact finite** replay. None of these is a new official full solution.

- Actual Lean run: the installed stock Lean 4.33.1 was invoked via standard input with `--threads=1 --trust=0 -DwarningAsError=true`. Exit 0. `LEAN.log` contains `#print axioms` for all 15 declarations. The only listed axioms are `propext`, `Classical.choice`, and `Quot.sound`; no `sorry`, `native_decide`, or extra axiom occurs. This is a Lean kernel check, not a source linter.
- Actual exact replay: Python 3 standard library only, exact integers and rational fractions. Exit 0. The output in `REPLAY.log` records 32,766 literal ring words, 183 shell intersections, 121,038 exhaustive three-criterion permutation comparisons, 27,000 rational phase averages, and 375 variance fixtures across 20,460 literal subsets. It does not infer any asymptotic bound from sampling.
- `SHA256SUMS` freezes all other files. Run `bash replay.sh /path/to/lean` with an installed Lean 4.33.1; the script checks correspondence with the frozen output. The two validation commands ran before the handoff in a read-only workspace; the snapshot supplies a reproducible filesystem-based wrapper for final review.
- Formal boundary: the algebraic and finite ordering lemmas are formal. The Perron/local CLT argument, weak convergence, KL and Rényi constants, rational phase Fourier calculation, TV limiting separation, and asymptotic balance of marginal entropies are on paper only.
