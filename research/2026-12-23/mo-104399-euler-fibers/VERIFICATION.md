# Independent verification

Run in an isolated directory:
```
bash replay.sh /absolute/path/to/lean-4.33.1
```
Default executable is the pinned shared recovery toolchain. The wrapper checks all payload SHA-256s, prints the version, checks Lean with one thread, trust level 0 and warnings as errors, and independently checks the audit allowlist. It then runs Python with isolated flags and compares output byte for byte.

Actual agent run: Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6), exit 0, 30 named declarations reviewed, only `propext`, `Classical.choice`, and `Quot.sound` or no axioms. The Lean file proves **universal finite integer algebra**, including uniform cutoff divisibility at arbitrary moduli, the finite ODE and derivative remainder, first-order Taylor correction, modular versions of critical nondegeneracy and separation, the binary residue rule, and collision recurrence algebra. It does not import a p-adic analytic framework or claim to mechanize the P-adic proof. Both fixed residues use kernel `decide`, not a compiler-based check.

Python exact modular computations use two independent routes: finite direct integer factorial products/powers with differentiated coefficients versus modular Horner and a distinct polynomial division/digit-lifting implementation. The program exhaustively tests histogram/critical-lift/image/collision formulae in 236 parameter models, with 738,636 target residues and 738,636 source evaluations. It also checks 2,208 normalization lifts, 25,320 exact evaluation comparisons, 5,130 ODE/value/derivative fixtures, 1,273 points across 45 complete Morse chart permutations, 24,108 truncated exponential controls, and the stated first-digit observations. These are independent finite checks, not proofs of analytic limits or platform acceptance.
