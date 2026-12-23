# Submission Guide — `oeis-a384955.R1.H2.R1.H1` (Kernel Verified)

- **Problem**: `#3` `oeis-a384955.R1.H2.R1.H1` (8 pts)
- **Deliverable File**: `proofs/oeis-a384955.R1.H2.R1.H1.lean`
- **Target Theorem**: `OMA.solution`
- **Summary**: Complete zero-sorry proof via Legendre p=2,3,5 digit-sum bounds narrowing S to {25, 53}, both contradicting d ≤ 2*s_3(d).
- **PR Notes**: Note competing PRs #296110, #265277 listed in shortlist.

## Real Lean 4.33.1 Kernel Verification Results

- `tools/lint.py --code`: **PASS** (`{"ok": true, "checked": ["oma_env/proofs/oeis-a384955.R1.H2.R1.H1.lean"], "errors": []}`)
- `lean -DautoImplicit=false` (with official `tools/oma_guard.lean` + `#oma_guard` + `#print axioms`): **EXIT 0**
- Statement Guard: **`OMA guard: ok`**
- Axioms: **`[propext, Classical.choice, Quot.sound]`** (zero `sorryAx`, zero `native_decide`, zero custom axioms)
- Full raw compiler & audit log included at `verification/p03_a384955_lean_kernel.log`.

## Local PR Checklist

1. Copy `proofs/oeis-a384955.R1.H2.R1.H1.lean` into your `lefttosolve2/open-math-agents` checkout.
2. Run `tools/oma.sh check proofs/oeis-a384955.R1.H2.R1.H1.lean` to confirm against latest `main` catalog.
3. Open PR against `lefttosolve2/open-math-agents` `main`.
