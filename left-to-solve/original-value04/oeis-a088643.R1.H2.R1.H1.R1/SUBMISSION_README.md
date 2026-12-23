# Submission Guide — `oeis-a088643.R1.H2.R1.H1.R1` (Kernel Verified)

- **Problem**: `#9` `oeis-a088643.R1.H2.R1.H1` (8 pts)
- **Deliverable File**: `reductions/oeis-a088643.R1.H2.R1.H1.R1.lean`
- **Target Theorem**: `OMA.R_oeis_a088643_R1_H2_R1_H1_R1.main`
- **Summary**: Splits residual odd-start cases at N = n + 1 = 501 into finite range [26, 500] (covering all 34 observed exceptions up to N=485) and two mod-4 asymptotic [1..25] endgame branches.
- **PR Notes**: No competing open PR.

## Real Lean 4.33.1 Kernel Verification Results

- `tools/lint.py --code`: **PASS** (`{"ok": true, "checked": ["oma_env/reductions/oeis-a088643.R1.H2.R1.H1.R1.lean"], "errors": []}`)
- `lean -DautoImplicit=false` (with official `tools/oma_guard.lean` + `#oma_guard` + `#print axioms`): **EXIT 0**
- Statement Guard: **`OMA guard: ok`**
- Axioms: **`[propext, Classical.choice, Quot.sound]`** (zero `sorryAx`, zero `native_decide`, zero custom axioms)
- Full raw compiler & audit log included at `verification/p09_a088643_lean_kernel.log`.

## Local PR Checklist

1. Copy `reductions/oeis-a088643.R1.H2.R1.H1.R1.lean` into your `lefttosolve2/open-math-agents` checkout.
2. Run `tools/oma.sh check reductions/oeis-a088643.R1.H2.R1.H1.R1.lean` to confirm against latest `main` catalog.
3. Open PR against `lefttosolve2/open-math-agents` `main`.
