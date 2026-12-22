# Reproduction

In this folder use the pinned Lean 4.33.1 toolchain and Python 3.10+:

    bash replay.sh ../toolchain/lean-4.33.1-linux/bin/lean

This checks all source/log hashes, prints Lean's version, runs its kernel check at trust 0 with fatal warnings, compares all 14 axiom reports exactly, and runs the independent Python replay. The toolchain binary path is local; supply the path to your own Lean 4.33.1 binary when replaying outside this workspace. Python's assertions must remain enabled.

Actual Lean exit 0 checked only standard axioms (propext, Classical.choice, Quot.sound). The rational deficit identity and nonnegative/equality charges, exact arc-period obstruction, active-constraint mixture, and scheduling arithmetic are kernel-checked. The graph theorems, integer normal-form arguments, and real frequency realization are paper proofs, not end-to-end Lean declarations.

The replay completely enumerates nonempty labelled simple graphs on two to four vertices, all assignments of weights -1,0,1, and every independent initial blocked set. A direct blocked-set DP recomputes 778,707 finite length optima; 526,500 independent literal-gap-generated prefixes check the deficit sum, and the semigroup residue thresholds and least periods agree. Separate rational active-constraint systems enumerate the 308 frequency-polytope vertices across these graphs, independent of the proposed induced-star representation. Exact rational deadline schedules check 76,524 prefix positions. The illustrative six-vertex example changes only its blocked prefix, collapsing period 3 to 1 when both isolated neutral labels are ready.
