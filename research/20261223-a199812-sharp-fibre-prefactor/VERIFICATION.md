# Verification boundary

Lean executable: Lean 4.33.1, x86_64-unknown-linux-gnu, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. A real run of
`lean --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean`
in the attached environment exited 0. All 14 printed audits are
axiom-free or use a subset of propext, Classical.choice, and Quot.sound.
Core.lean uses Lean Init only. It certifies the mutually inverse,
weight-preserving low-block split and reconstruction used by (3),
a finite coefficient convolution envelope, the seeded continuant
identity and the cleared rational arithmetic behind the germ gap.
It does not certify ordinal arithmetic, the analytic GF identities,
weak convergence, the local limit, or the final asymptotic.

A separate real `python3 -I -B -` execution of replay.py exited 0.
Binary split histograms represent 290,512 literal bracketings through
13 leaves (65,864 weighted join cases). Across 20,299 distinct labels
it checks 317,388 positive-factorization coefficients by two extractions.
It also checks 20,298 mass bounds and 7,801 hazard comparisons exactly
at rational subcritical points, 3,725 seeded-continuant comparisons,
64 closed-form germ widths, and 56 finite geometric envelope inequalities.
The finite replay does not establish an analytic limit.

Materialize all files and run `bash replay.sh /path/to/lean`.
This pins the toolchain, checks hashes, reproduces both logs and
checks the list of audited axioms. The producer was read-only and
ran the toolchain and Python directly on the frozen sources by stdin;
the file-based wrapper is supplied for the independent root replay.
No canonical statement proof or official submission was attempted.
