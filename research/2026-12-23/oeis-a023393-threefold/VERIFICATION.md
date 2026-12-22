# Verification boundaries and replay

Lean version: 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
From this directory set LEAN=/path/to/pinned/lean and run bash replay.sh. The command uses --stdin --threads=1 --trust=0 -DwarningAsError=true. The file uses only the bundled Lean libraries. All 22 printed axiom audits are axiom-free or limited to propext, Classical.choice and Quot.sound. Both finite certificates and the 27/25 coordinate inequalities use kernel decide. There is no sorry, axiom declaration, external proof oracle, or native_decide.

Python reads the literal Lean trees, confirms each leaf with a separately implemented polynomial evaluator, and checks Machin's rational bounds. It then searches the two root boxes independently with a different branching policy and degree-ten lower cosine instead of degree six. Finally it constructs the witness orbits using iterated rational rotation and checks all 651 pair inequalities. Optional build_cover.py reproduces the compact covers using edge-cell contraction by verified splits.

The orbit recentering, angular successor, anti-diagonal exchange, monotonic endpoint bounds, and plane interpretation are proved on paper in PROOF.md. The computation does not discharge the unchanged OMA.R_oeis_a023393_R1.H2. There is no claimed official verdict or submission.
