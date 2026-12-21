# Replay

Run the pinned Lean 4.33.1 `lean --trust=0 --stdin < ExcessStem.lean`; standard foundational axioms only (three named benchmark arithmetic declarations are axiom-free). Run `python3 -I verify_criterion.py` for the exact binomial crossover scan and `python3 -I verify_boards.py` for 74,924 augmenting-path versus literal rectangular König counts and 60 independent benchmark fixtures. These validate local arithmetic and cases, not a stock full Lean theorem. No external write or official verification was run.
