# Verification

Use Lean 4.33.1 at commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. The run was `cat Core.lean AXIOMS.txt | lean --stdin --threads=1 --trust=0 -DwarningAsError=true`; actual exit 0 and 26 axiom report lines, all standard. Run `python3 -I -B replay.py` (actual exit 0, standard library only). No disk writes were needed to run either check on the read-only executor. Verify the bytes with `sha256sum -c SHA256SUMS`. Real CDF, density, quantile, and mollification results are rigorous paper proofs, not Lean or the official checker.
