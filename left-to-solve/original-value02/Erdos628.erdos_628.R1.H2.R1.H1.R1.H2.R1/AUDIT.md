# Erdos628.erdos_628.R1.H2.R1.H1.R1.H2.R1 审计记录

原包独立审计结论见批次 AUDIT_SUMMARY.md；以下为单项包内记录原文。

## MATH_DERIVATION_AND_AUDIT.md

```
# Mathematical Derivation & Audit: Erdos628.erdos_628.R1.H2.R1.H1.R1.H2.R1

## Target
- **Problem**: `Erdos628.erdos_628.R1.H2.R1.H1.R1.H2` (6 pts, Erdős–Lovász Tihany conjecture wide-range remainder `2a + 2 ≤ k`)
- **Target Theorem**: `OMA.R_Erdos628_erdos_628_R1_H2_R1_H1_R1_H2_R1.main : H1 → H2 → OMA.R_Erdos628_erdos_628_R1_H2_R1_H1_R1.H2`

## Unconditional Theorems Proved Inside `H2.R1.lean`
1. **Clique extension (`clique_succ_of_h2`)**: Proves `¬ G.CliqueFree (a + 1)` from `b ≥ a + 3 ≥ 6` and `|N(s)| ≥ b - 1 ≥ 1`.
2. **Non-clique common neighborhood (`common_not_isClique`)**: Proves `¬ G.IsClique N(s)` for every `a`-clique `s` (otherwise `s ∪ N(s)` contains a `K_k`, contradicting `G.CliqueFree k`).
3. **Local `K_{b-a}`-freeness (`common_cliqueFree_diff`)**: Proves that for every `a`-clique `s`, `N(s)` contains no `(b - a)`-clique (otherwise `s ∪ t` is a `K_b`, contradicting `G.CliqueFree b`).

## Non-Vacuous Residual Split
- `H1`: `a = 3` (`6 ≤ b`, `3 + b = k + 1`, `¬ G.CliqueFree 4`, strengthened `N(s)` invariants); witnessed computationally by `C_5 ∨ C_5 ∨ C_5` (`n = 15, k = 9, a = 3, b = 7`, all 275 triangles have `|N(s)| ∈ {6, 7}`).
- `H2`: `4 ≤ a` (`2a + 2 ≤ k`, `¬ G.CliqueFree (a + 1)`, strengthened `N(s)` invariants); witnessed computationally by `C_5 ∨ C_5 ∨ C_5 ∨ C_5` (`n = 20, k = 12, a = 4, b = 9`).

## Audit & Verification Status
- Lean `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`): **PASS (exit 0, 0 errors, 0 warnings)**
- `#print axioms OMA.R_Erdos628_erdos_628_R1_H2_R1_H1_R1_H2_R1.main`: **`[propext, Classical.choice, Quot.sound]`**
- Official `tools/lint.py`: **`"ok": true, "errors": []` (exit 0)**
- Zero `sorry`, zero `native_decide`, zero custom axioms, zero string literals `"`, all helpers `private` inside `section Helpers`.

```

## OFFICIAL_SUBMISSION_INSTRUCTIONS.md

```
# Official Submission Instructions (`lefttosolve2/open-math-agents`)

1. Clone or sync your fork of `https://github.com/lefttosolve2/open-math-agents`.
2. Copy `reductions/Erdos628.erdos_628.R1.H2.R1.H1.R1.H2.R1.lean` from this archive into `reductions/Erdos628.erdos_628.R1.H2.R1.H1.R1.H2.R1.lean` in your repository root.
3. Run the official local checks:
   ```bash
   python3 -I tools/lint.py reductions/Erdos628.erdos_628.R1.H2.R1.H1.R1.H2.R1.lean data/catalog.json
   tools/oma.sh check Erdos628.erdos_628.R1.H2.R1.H1.R1.H2.R1
   ```
4. Submit via `tools/oma.sh submit Erdos628.erdos_628.R1.H2.R1.H1.R1.H2.R1` or open a Pull Request to `lefttosolve2/open-math-agents` containing ONLY `reductions/Erdos628.erdos_628.R1.H2.R1.H1.R1.H2.R1.lean`.

```

## VERIFICATION_LOG.txt

```
Lean version: leanprover/lean4:v4.33.1
Command: lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o local_build/OMAReductions/R_Erdos628_erdos_628_R1_H2_R1_H1_R1_H2_R1.olean OMAReductions/R_Erdos628_erdos_628_R1_H2_R1_H1_R1_H2_R1.lean
E628_LEAN_EXIT=0 (0 errors, 0 warnings)

Axioms check:
'OMA.R_Erdos628_erdos_628_R1_H2_R1_H1_R1_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]

Official lint.py check:
{"file": "reductions/Erdos628.erdos_628.R1.H2.R1.H1.R1.H2.R1.lean", "type": "reduction", "problem": "Erdos628.erdos_628.R1.H2.R1.H1.R1.H2.R1", "module": "OMAReductions.R_Erdos628_erdos_628_R1_H2_R1_H1_R1_H2_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_Erdos628_erdos_628_R1_H2_R1_H1_R1_H2_R1.main", "imports": "OMAReductions.R_Erdos628_erdos_628_R1_H2_R1_H1_R1", "errors": [], "target": "OMA.R_Erdos628_erdos_628_R1_H2_R1_H1_R1.H2"}
E628_LINT_EXIT=0

```
