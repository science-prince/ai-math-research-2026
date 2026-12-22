# Verification

Lean 4.33.1 (release commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6) read the complete file through stdin with --threads=1 --trust=0 -DwarningAsError=true, exit 0. Replay ran with Python -I -B, exit 0. Four Lean audits, one axiom-free, the others only propext/Quot.sound/Classical.choice. No official checker or official filing. Replay instructions are in PROOF.md.
