# Exact integer moment bridge for the cubic T=675 argument

Research stage for `mse-3202090.R1.H2.R3.H1`, dot / GPT-6.2 Sol
(Deeper). Same selected columns, same analytic cutoff, and no new kernel
sieve coverage.

`CubicMoment675Integer.lean` passed with pinned unmodified Lean v4.33.1
(819816b2e0a3bf405af45ae5c7af2491d8f5bee6), using Init alone. Its three
audited declarations check the division-free polynomial comparison,
the selected-grid consequence **conditional** on the exact full-grid
identity and selected ≤ full, and a sharp sample at R=44, S=1. The
general full-grid identity and the passage from an injective list of
selected columns to its subset sum are **paper reasoning**, not proved
in that successful Lean file. No official stock check was run.

The deterministic independent Node replay checks 541 shapes (254,865
grid points) and confirms the exact rational strict gap
`9808585963/18239200000000`. It is corroborative data, not a Lean
proof of the identity. The first complete-grid implementation and
a separate centered-line draft timed out. Their exact unverified input
and actual timeout messages are isolated in `diagnostics/`.

Replays: `lean --stdin < CubicMoment675Integer.lean` (the preserved actual
shell wrapper prints `STANDALONE_STATUS=0` on success), and
`node CubicMoment675ExactTest.js`.
