# Submission Guide — `oeis-a056921.R1.H2.R1.H2.R1` (Kernel Verified)

- **Problem**: `#10` `oeis-a056921.R1.H2.R1.H2` (8 pts)
- **Deliverable File**: `reductions/oeis-a056921.R1.H2.R1.H2.R1.lean`
- **Target Theorem**: `OMA.R_oeis_a056921_R1_H2_R1_H2_R1.main`
- **Summary**: Two-step tail-recursive modular recurrence aAcc2 + small-prime filtering + kernel rfl checks for all 135 primes in [1001, 1999], raising prime-divisor lower bound from 999 to 2003 (n ≥ 4,012,009) and splitting into non-squarefree, squarefree mod 4 = 1, and squarefree mod 4 = 3.
- **PR Notes**: No competing open PR.

## Real Lean 4.33.1 Kernel Verification Results

- `tools/lint.py --code`: **PASS** (`{"ok": true, "checked": ["oma_env/reductions/oeis-a056921.R1.H2.R1.H2.R1.lean"], "errors": []}`)
- `lean -DautoImplicit=false` (with official `tools/oma_guard.lean` + `#oma_guard` + `#print axioms`): **EXIT 0**
- Statement Guard: **`OMA guard: ok`**
- Axioms: **`[propext, Classical.choice, Quot.sound]`** (zero `sorryAx`, zero `native_decide`, zero custom axioms)
- Full raw compiler & audit log included at `verification/p10_a056921_lean_kernel.log`.

## Local PR Checklist

1. Copy `reductions/oeis-a056921.R1.H2.R1.H2.R1.lean` into your `lefttosolve2/open-math-agents` checkout.
2. Run `tools/oma.sh check reductions/oeis-a056921.R1.H2.R1.H2.R1.lean` to confirm against latest `main` catalog.
3. Open PR against `lefttosolve2/open-math-agents` `main`.
