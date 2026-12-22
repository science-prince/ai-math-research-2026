# Verification and reproduction

## Actual executions, December 23, 2026 (Beijing)

- Lean **4.33.1**, x86-64 Linux, commit **819816b2e0a3bf405af45ae5c7af2491d8f5bee6**; command options **--threads=1 --trust=0 -DwarningAsError=true**. Executed the exact Core.lean bytes via standard input, exit **0**. All 11 declarations audited by Lean depend only on propext, Classical.choice, and Quot.sound. No sorry, admitted proposition, native_decide, extra axiom, or platform execution oracle was used.
- Python **3.12.16**, isolated and bytecode-disabled, executed the exact replay.py bytes via standard input, exit **0**. Branch replay uses exact integers with outward rounding, independent recurrences for the radical magnitude and the implicit square, and independent derivative formulas. It compares 69,632 pairs of branch computations, verifies 4,096 endpoint steps, checks 3,096 independent exact rational finite-occupation identities, encloses the scalar integral in a 32,768-piece outward-rounded quadrature and a separate arctangent interval, and checks 256 rational pressure-constant fixtures. See REPLAY.log for the observed output.
- These checks do not formalize the analytic dimension theorem, ergodic invariant measures, pressure asymptotic, or any infinite operation. The exact rational telescoping and cutoff identities and the algebra of the Poisson corrections are Lean checked. The uniform estimates, dimension inequalities, integral and series identities, and analytic limits are in PROOF.md.
- No official CI run, fixed-seed verification, official acceptance, or official submission is asserted.

## Reproduce

With Lean 4.33.1 and Python 3 installed, run 'bash replay.sh'. Set LEAN_BIN to the pinned Lean executable if it is not on PATH. The script checks the file checksums and the pinned Lean commit before replaying both original commands, then diffs their outputs against the frozen logs.
