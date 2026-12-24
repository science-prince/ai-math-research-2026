# Verification and scope

From this folder, with Lean 4.33.1 and Python 3.10+ installed, run:

    sha256sum -c SHA256SUMS
    lean --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean | diff - LEAN.log
    python3 -I -B replay.py | diff - REPLAY.log

Use a shell with pipefail enabled, or use replay.sh, which also checks command exit codes:

    bash replay.sh /path/to/lean

The exact checked Lean binary was version 4.33.1. All 15 axiom audits depend only on subsets of propext and Quot.sound. Core.lean proves the three-position radix split, count extraction, empty/nonempty logic, abstract all-subset uniqueness for the merge, translation and list-sum identities, the polynomial span bound, and the sharp quadratic coefficient guard for adjoining a point. It is not a formal encoding of the analytic limit or the official Finset/sInf declaration; the final real-limit and asymptotic sharpness theorems are proved in PROOF.md. No unchecked compiled object, nonstandard axiom, native computation, or admitted proposition is used.

The independent deterministic Python program generates every subset mean as a reduced integer ratio, and compares sampled full families with an explicit combinations/Fraction construction. It checks 1,545 actual merged sets with 208,635 means, 536,235 affine subset-pair intersections, 12 explicit sharp shift families, and the arbitrary-ending merge count on 2,285 binary-tree levels. These exact finite checks are corroboration, not a substitute for the proof. No online service, competition checker, or official CI is claimed.
