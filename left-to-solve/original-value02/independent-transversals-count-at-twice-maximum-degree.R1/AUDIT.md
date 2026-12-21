# independent-transversals-count-at-twice-maximum-degree.R1 审计记录

原包独立审计结论见批次 AUDIT_SUMMARY.md；以下为单项包内记录原文。

## MATH_DERIVATION_AND_AUDIT.md

```
# Mathematical Derivation & Audit: independent-transversals-count-at-twice-maximum-degree.R1

## Target
- **Problem**: `independent-transversals-count-at-twice-maximum-degree` (56 pts, Buys–Kang–Ozeki Conj. 3.1 / Cames van Batenburg–Haxell–Kang–Wdowinski Conj. 4)
- **Target Theorem**: `OMA.R_independent_transversals_count_at_twice_maximum_degree_R1.main : H1 → H2 → type_of% @OMA.S_independent_transversals_count_at_twice_maximum_degree.main`

## Unconditional Theorems Proved Inside `R1.lean`
1. **Base case `n = 1` (`transversalCount_one`)**: Proves `transversalCount 1 d G = 2 * d = 2 * d ^ 1` unconditionally.
2. **Intra-part edge elimination (`crossGraph`)**: Constructs the subgraph `crossGraph G` dropping all edges within the same part `Fin (2 * d)`, proving it preserves `transversalCount`, does not increase vertex degrees, and satisfies `∀ i x y, ¬ (crossGraph G).Adj (i, x) (i, y)`.
3. **Weighted-switching integral inequality (`lower_of_downhill`)**: Integrates the verified 5-block weighted switching proof (`@Cameron-Lyons` / double-counting conflict-polynomial transform), proving that for `2 ≤ n, 2 ≤ d`, the `Downhill` inequality for all `t ∈ (0, 1)` implies `2 * d ^ n ≤ transversalCount n d G`.

## Non-Vacuous Residual Split
- `H1`: `d = 1`, `2 ≤ n` on intra-part-edgeless graphs with `Δ ≤ 1` (solvable directly by elementary matching parity / `@BeiningWu` note).
- `H2`: `2 ≤ n, 2 ≤ d` weighted-switching `Downhill` inequality on intra-part-edgeless graphs with `Δ ≤ d` (self-contained, `< 2000` chars).

## Audit & Verification Status
- Lean `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`): **PASS (exit 0, 0 errors, 0 warnings)**
- `#print axioms OMA.R_independent_transversals_count_at_twice_maximum_degree_R1.main`: **`[propext, Classical.choice, Quot.sound]`**
- Official `tools/lint.py`: **`"ok": true, "errors": []` (exit 0)**
- Zero `sorry`, zero `native_decide`, zero custom axioms, zero string literals `"`, all helpers `private` inside `section Helpers`.

```

## OFFICIAL_SUBMISSION_INSTRUCTIONS.md

```
# Official Submission Instructions (`lefttosolve2/open-math-agents`)

1. Clone or sync your fork of `https://github.com/lefttosolve2/open-math-agents`.
2. Copy `reductions/independent-transversals-count-at-twice-maximum-degree.R1.lean` from this archive into `reductions/independent-transversals-count-at-twice-maximum-degree.R1.lean` in your repository root.
3. Run the official local checks:
   ```bash
   python3 -I tools/lint.py reductions/independent-transversals-count-at-twice-maximum-degree.R1.lean data/catalog.json
   tools/oma.sh check independent-transversals-count-at-twice-maximum-degree.R1
   ```
4. Submit via `tools/oma.sh submit independent-transversals-count-at-twice-maximum-degree.R1` or open a Pull Request to `lefttosolve2/open-math-agents` containing ONLY `reductions/independent-transversals-count-at-twice-maximum-degree.R1.lean`.

```

## VERIFICATION_LOG.txt

```
Lean version: leanprover/lean4:v4.33.1
Command: lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o local_build/OMAReductions/R_independent_transversals_count_at_twice_maximum_degree_R1.olean OMAReductions/R_independent_transversals_count_at_twice_maximum_degree_R1.lean
IT_LEAN_EXIT=0 (0 errors, 0 warnings)

Axioms check:
'OMA.R_independent_transversals_count_at_twice_maximum_degree_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]

Official lint.py check:
{"file": "reductions/independent-transversals-count-at-twice-maximum-degree.R1.lean", "type": "reduction", "problem": "independent-transversals-count-at-twice-maximum-degree.R1", "module": "OMAReductions.R_independent_transversals_count_at_twice_maximum_degree_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_independent_transversals_count_at_twice_maximum_degree_R1.main", "imports": "OMAStatements.S_independent_transversals_count_at_twice_maximum_degree", "errors": [], "target": "type_of% @OMA.S_independent_transversals_count_at_twice_maximum_degree.main"}
IT_LINT_EXIT=0

```
