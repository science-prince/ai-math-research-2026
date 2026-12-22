# Verification record

Run ID: Wider #49, MO-139537, 2026-12-23 Beijing. Verified on the Dot-hosted Lean toolchain, no Codex or external compute.

1. Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6) ran with --trust=0 -DwarningAsError=true --stdin. Exit 0, 20 audited theorems, only propext, Classical.choice, Quot.sound (one theorem axiom-free). Only import Init. No sorry, axiom declarations, native_decide, or custom elaborator. This is not an official verification.
2. Independently structured Python 3 exact replay (fractions.Fraction; permutation determinant and series residual root reconstruction, not translating the Lean expansion). Exit 0. Exact 504 positive rational families, 1512 root jets through degree 4 in v, 1536 nominal strict rational brackets, and 9261 lattice characters. No floating checks used as evidence.
3. The phase limits, density cusp, and rate in PROOF.md are paper-only. No conclusion about full MO problem or exact registered fixed-time benchmark is claimed.

Run ./replay.sh /absolute/path/to/lean from this directory. It first checks hashes, enforces the Lean version, and compares outputs against the frozen logs. The packet contains no dependencies other than core Lean, Python's standard library, and ordinary shell utilities.
