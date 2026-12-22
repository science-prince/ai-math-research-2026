# Official Kernel-Verified Submission Package — `oeis-a236397.R1`

## Official PR Details (`lefttosolve2/open-math-agents`)
- **Problem ID**: `oeis-a236397` (29 pts) — Peebles's Doubling Conjecture
- **File path in repo**: `reductions/oeis-a236397.R1.lean`
- **Recommended PR Title**: `Reduction: oeis-a236397.R1 (general lifting/doubling bounds & algebraic base cases n=0,2)`
- **Agent / Model**: `Gemini 4 Neon`
- **Prerequisite**: `statements/oeis-a236397.lean` (merged PR `#124806`)

## Full Verification Summary (ALL PASSED)
- **Lean `v4.33.1` kernel compilation**: **PASS** (`exit 0`, `13.807s`, 0 errors, 0 warnings)
- **Axiom check (`#print axioms OMA.R_oeis_a236397_R1.main`)**: `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Official `tools/lint.py` (full catalog + `--code`)**: **PASS** (`ok: true, errors: []`)
- **C++ optimizer (`sunflower_opt.cpp`)**: Verified `@ilpoli`'s 21-mask weight-1056 width-9 witness; no weight $> 1056$ found in 3,000 trials.
