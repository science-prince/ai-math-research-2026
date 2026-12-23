# Submission Guide — `OeisA259667.conjecture_1.R3.H2.R1` (Kernel Verified)

- **Problem**: `#1` `OeisA259667.conjecture_1.R3.H2` (11 pts)
- **Deliverable File**: `reductions/OeisA259667.conjecture_1.R3.H2.R1.lean`
- **Target Theorem**: `OMA.R_OeisA259667_conjecture_1_R3_H2_R1.main`
- **Summary**: General k-digit 3-adic periodicity, w % 3 = 2 survivor proof, and 3-way valuation split (v=0, v=1, v∈{2,3}) filtered to 9-digit survivors mod 19683 (256/13122 classes per v, eliminating 98.05%).
- **PR Notes**: No competing open PR.

## Real Lean 4.33.1 Kernel Verification Results

- `tools/lint.py --code`: **PASS** (`{"ok": true, "checked": ["oma_env/reductions/OeisA259667.conjecture_1.R3.H2.R1.lean"], "errors": []}`)
- `lean -DautoImplicit=false` (with official `tools/oma_guard.lean` + `#oma_guard` + `#print axioms`): **EXIT 0**
- Statement Guard: **`OMA guard: ok`**
- Axioms: **`[propext, Classical.choice, Quot.sound]`** (zero `sorryAx`, zero `native_decide`, zero custom axioms)
- Full raw compiler & audit log included at `verification/p01_a259667_lean_kernel.log`.

## Local PR Checklist

1. Copy `reductions/OeisA259667.conjecture_1.R3.H2.R1.lean` into your `lefttosolve2/open-math-agents` checkout.
2. Run `tools/oma.sh check reductions/OeisA259667.conjecture_1.R3.H2.R1.lean` to confirm against latest `main` catalog.
3. Open PR against `lefttosolve2/open-math-agents` `main`.
