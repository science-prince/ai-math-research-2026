# Submission Guide — `oeis-a253279.R1.H1` (Kernel Verified)

- **Problem**: `#4` `oeis-a253279.R1.H1` (9 pts)
- **Deliverable File**: `proofs/oeis-a253279.R1.H1.lean`
- **Target Theorem**: `OMA.solution`
- **Summary**: Complete zero-sorry proof of Set.MapsTo a (Set.Ici 1) (Set.Ici 1) via spiral corner geometry and explicit admissible witness M*P.
- **PR Notes**: No competing open PR.

## Real Lean 4.33.1 Kernel Verification Results

- `tools/lint.py --code`: **PASS** (`{"ok": true, "checked": ["oma_env/proofs/oeis-a253279.R1.H1.lean"], "errors": []}`)
- `lean -DautoImplicit=false` (with official `tools/oma_guard.lean` + `#oma_guard` + `#print axioms`): **EXIT 0**
- Statement Guard: **`OMA guard: ok`**
- Axioms: **`[propext, Classical.choice, Quot.sound]`** (zero `sorryAx`, zero `native_decide`, zero custom axioms)
- Full raw compiler & audit log included at `verification/p04_a253279_lean_kernel.log`.

## Local PR Checklist

1. Copy `proofs/oeis-a253279.R1.H1.lean` into your `lefttosolve2/open-math-agents` checkout.
2. Run `tools/oma.sh check proofs/oeis-a253279.R1.H1.lean` to confirm against latest `main` catalog.
3. Open PR against `lefttosolve2/open-math-agents` `main`.
