# Verification

From this folder run `bash replay.sh /path/to/lean-4.33.1-linux/bin/lean`, with Python 3 available. No imports beyond the Lean distribution, no external libraries, no network. Hashes identify the source and original receipts.

The actual local Lean 4.33.1 run used `--stdin --threads=1 --trust=0 -DwarningAsError=true` and exited 0 with 16 audited declarations, only standard axioms. The actual independent `python3 -I -B replay.py` run exited 0 (324 constant jets, 36 exact-quadratic fixtures through the recorded truncation, 864 arbitrary first tails and 3,168 leading gauge perturbations). The formal geometry and analysis are paper-only; see PROOF.md. Exact fixture verification is not substitution of the theorem with finite sampling.
