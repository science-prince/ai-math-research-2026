# Reproducibility and validation boundary

Executed 2026-12-22 UTC (2026-12-23 Beijing), in the existing Dot Cloud environment; no cloud quota, network service or repository mutation was used for verification. To reproduce with the pinned Lean binary:

    lean --version
    lean --threads=1 --trust=0 -DwarningAsError=true SplineGap.lean
    python -I -B replay.py

The actual read-only execution used the identical sources through standard input to pinned Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, x86_64 Release) and Python 3.12.16. Both exited 0. LEAN.log contains 23 axiom audits, all exactly propext, Classical.choice, Quot.sound. No admitted theorem, user axiom, native computation bypass, or Mathlib is needed. The rational finite core covers mass-matrix quadratic identities and positivity bounds, nodal/moment/cubic integration algebra, exact inverse-defect accounting and the quadratic extension coordinates for the boundary coefficient. In the rational quadratic-extension arithmetic closed goals are discharged with kernel decide. The continuous hat projection proof, spectral/Neumann reasoning, asymptotic estimates, topology of lifts and rounding argument are the paper proof, not claimed as formalized.

The replay compares an acceleration-space Thomas solve with a separately derived Hermite velocity-space solve, using rational dense elimination for the 473 seeded/random and basis fixtures. Exact independent cubic integration matches all masses, nodal coefficients and bounds. It also solves 12 exact finite boundary systems, replays four critical endpoint profiles, five unrounded asymptotic scale families and eight rounded critical lifts at native integer N. Assertions use Python Fraction, not float. Floats are used for human-readable output only. The normalized gap of the *unrounded* ideal sequence is 3.00764460356 at N=1536; rounded examples have oscillating finite endpoint corrections, so the printed rounded coefficients are not evidence of a fitted limit. The rigorous asymptotic is from the proof.

The registered Left to Solve target, current status, and any candidate official PR were not live-checked or submitted. This packet is a mathematically distinct partial result in the original problem's flat scope. No overall claim of full formalization or official acceptance.
