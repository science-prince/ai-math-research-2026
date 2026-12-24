# Reproducibility and scope

Run from this folder:

    bash replay.sh /absolute/path/to/Lean-4.33.1/bin/lean

Verified on the pinned Lean 4.33.1 build, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. The actual invocation was lean --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean, with the core delivered on stdin. Exit 0. All 19 audited theorems use only propext, Classical.choice and Quot.sound; none uses extra axioms, unchecked decisions, or assumed hypotheses of the advertised analytic theorem. Exact kept log: LEAN.log.

The actual independent Python run was python3 -I -B - < replay.py and exited 0. It checks trimmed powers by exact integer inequalities, Fubini by forward start and reversed point counts, mass distribution by forward relocation and independent backward path products, and the exact scalar cap product. All randomness is a deterministically seeded choice of exact rational fixtures. Exact kept log: REPLAY.log.

The complete analytic theorem is a paper proof, not a kernel claim. Neither test suite verifies a short-interval prime theorem, ensures the OEIS prefix, or judges an official submission. The wrapper verifies content hashes, toolchain version, standard-only axiom count and equality with both kept logs. Only the 10 payload files are hashed; the manifest itself is separately hashed at handover.
