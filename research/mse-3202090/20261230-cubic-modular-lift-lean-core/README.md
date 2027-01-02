# Strict modular lift core replay

Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6), native executable, standalone Lean.Elab.Tactic.Grind import. No Mathlib, stock checker, or external certificate interpreted as a proof.

    TIMEFORMAT='lean_elapsed=%R seconds'; time (timeout --kill-after=2s 100s lean --stdin < CubicExponentLiftCore.lean)

Actual EXIT 0 and 34.282 seconds. The 25 printed audits show only propext, Classical.choice, Quot.sound or no axioms. There are no sorry, native_decide, or external attestations.

SHA-256 source and actual stdout/timing:

    0dab8c199da08ffa18be680e81b1fb26de8577fd43fb0ffa1112224b51f78cba
    1490b1213d49f56e2c1675c56c8dbd174ac21e3e9aafb78463e07fc99e15c071

The core proves binary modular power correctness, preserving every lift e+jD, the local cubic-image condition forced by an exact equation, legitimate zero-base skip, conditional Fermat-period incorporation, and the complete generic induction from no survivor to no equation. It checks all 14 stages and 139 reference modulus entries for period compatibility, and formalizes full all-exponent exclusions at the four explicit bases 73,97,193,241. Only the listed small Fermat examples and modulus 4951 are tested in the kernel; table compatibility for all 139 entries is not an assertion that all their Fermat tests were replayed. It does not check every base q<10^9, nor the analytic determinant or the entire registered leaf.
