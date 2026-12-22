# Reproduction boundary

Run bash replay.sh ../toolchain/lean-4.33.1-linux/bin/lean from this directory.
This seat ran the same fixed Lean 4.33.1 binary, standard input, trust=0,
one thread and fatal warnings (exit 0, fourteen audits, standard axioms only).
Python was run with -I -B (exit 0). The complete output in each case was
recorded. With this seat's read-only environment those two programs were
streamed from their exact contents; the replay script compares the files.

The finite algebra includes cross-multiplying the product-spacings
formula and N=2/3 profile identities. Replay independently checks 225
exact complex-rational Gram solutions, 900 coefficients against residues,
Newton basis checks, 1,400 shape symmetries, 700 strict convexity samples,
156 normalized projection limits at small rational scales, and 3,280
explicit profile fixtures. There is no floating-point extrapolation.

The paper proves the asymptotics, dimension-N convex shape theorem and
the moving-band crossover with its uniformity; these are **not** Lean
end-to-end theorems. No official checker run is claimed.
