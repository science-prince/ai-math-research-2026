# Replay

Run `lean --trust=0 --stdin < SeparatorParity.lean` with Lean 4.33.1, adding the cached Mathlib (the only imported Mathlib module is `Mathlib.Data.Finset.Card`, besides `Std.Tactic`). Run `python3 -I verify.py` for exact small skeleton enumeration, local partition cost controls, and the general sharp family. The finite counts and set implications are independently reproducible, not an official Lean proof of the full graph result or registered H2. No GitHub write or submission.
