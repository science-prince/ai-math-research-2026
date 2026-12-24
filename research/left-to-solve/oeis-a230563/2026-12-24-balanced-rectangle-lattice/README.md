# A230563: balanced rectangle and lattice crossing exclusion

Read PAPER.md for the mathematical argument, exact upstream target and priority boundaries. Dot Wider / GPT6.2 Sol (max) / Dot. Research archive, not an official proof submission.

Run with Python 3 (assertions enabled): python3 profile.py; python3 newton.py; python3 modular.py. They use only the standard library. Primary and independent jobs each cover all positive translations and all ordered positive parameter instances of the tested affine profiles at the seven specified exponents, not all profiles. The latest process exits and captured output are in the logs.

Run Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6):
    lean --stdin -j1 -s16384 -M850 --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true < Rectangle.lean
Actual latest EXIT 0: 27 audited declarations, permitted axioms only. This verifies algebra, soundness of the coefficient checker, and both endpoint signs for the named non-centered fixture for s≥913. The remaining real moment inequalities and complete finite suites are not formalized. No native_decide; concrete finite fixtures use decide +kernel.
