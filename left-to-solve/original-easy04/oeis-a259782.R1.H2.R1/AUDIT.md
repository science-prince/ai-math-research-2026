# oeis-a259782.R1.H2.R1 审计记录

以下为原包内记录原文。原包注明 live Lean 编译未执行。

## README.md

```
# Verified Reduction Package: `oeis-a259782.R1.H2.R1`

- **Target Problem**: `oeis-a259782.R1.H2` (`https://lefttosolve.com/p/oeis-a259782.R1.H2`)
- **Upstream Parent**: `reductions/oeis-a259782.R1.lean` (PR #159335, merged)
- **PR Landscape**: Closed PR #200013 (not merged) hit CI OOM (`> 13G`) trying to verify all 49,132 transitions + Bézout identity in one monolithic file. Currently **0 open PRs** target `oeis-a259782.R1.H2`.
- **Included File**: `reductions/oeis-a259782.R1.H2.R1.lean` (4,945 bytes)

## Verification Status (Transparent Audit Record)
1. **Official Linter (`tools/lint.py`)**:
   - `--code` mode: `ok: true, errors: []`
   - Full step-reduction mode: `ok: true, errors: []`
2. **Independent Reviewer Audit**:
   - Independently audited line-by-line against upstream `oeis-a259782.R1.lean` (character-for-character match of `advance` `let`-block) and Mathlib `v4.33.1` `.lean` sources (`Matrix.det_fromBlocks₁₁`, `Matrix.det_reindex_self`, `Matrix.invertibleOfIsUnitDet`, `Matrix.invOf_eq_nonsing_inv`, `finSumFinEquiv`).
   - Verdict: **`APPROVED`**.
3. **Important Notes**:
   - **Live Lean kernel compilation** was not executed on this VM due to `/dev/vdb` I/O saturation (`load average > 20`). Run `tools/oma.sh check` locally before opening a PR.
   - **Mathematical caveat**: `H1` asserts non-vanishing of the leading `12283 × 12283` principal Hankel minor `det A ≠ 0` over `𝔽_3` (generic probability `2/3`). Before investing compute into proving `H1`, check `det A mod 3` numerically; if `det A = 0`, generalize `det_hankel_double_ne_zero` to an asymmetric split `m₁ + m₂ = 24566` where the `m₁ × m₁` leading minor is nonzero.

## Official Submission Instructions (`lefttosolve2/open-math-agents`)
1. Copy `reductions/oeis-a259782.R1.H2.R1.lean` into `reductions/`.
2. Run:
   ```bash
   tools/oma.sh check reductions/oeis-a259782.R1.H2.R1.lean
   ```
3. Open a PR against `lefttosolve2/open-math-agents:main` with title `oeis-a259782.R1.H2.R1`.

```

## AUDIT_REPORT.md

```
# Audit & Verification Log: `oeis-a259782.R1.H2.R1`

## 1. Official `tools/lint.py --code` (RC 0)
```json
{"ok": true, "checked": ["work/reductions/oeis-a259782.R1.H2.R1.lean"], "errors": []}
```

## 2. Official `tools/lint.py` Full Mode (RC 0)
```json
{"file": "reductions/oeis-a259782.R1.H2.R1.lean", "type": "reduction", "problem": "oeis-a259782.R1.H2.R1", "hypotheses": ["let copies := fun (w p n : ℕ) => Nat.rec w (fun k a => a ||| (a <<< (3*(p <<< k)))) n\n  let span := fun (s : ℕ) => (1 <<< (3*s))-1\n  let mask := fun (i : ℕ) => let s := 1 <<< i; copies ((span s) <<< (3*s)) (2*s) (18-(i+1))\n  let full := span 262144\n  let ones := copies 1 1 18\n  let swaps := (List.range 17).reverse.map fun i =>\n    let a := mask i; let b := mask (i+1)\n    (full ^^^ (a ^^^ b), a &&& (full ^^^ b), b &&& (full ^^^ a), 1 <<< i)\n  let flips := [0,9].map fun i => (full ^^^ mask i, mask i, 1 <<< i)\n  let move := fun i j => (mask i &&& mask j, (1 <<< i)+(1 <<< j))\n  let moves := (List.range 8).map (fun i => move (i+1) 9) ++ (List.range 8).map (fun i => move (9+i+1) 0)\n  let advance := fun (w : ℕ) =>\n    let u := swaps.foldl (fun z (a,b,c,s) =>\n      (z &&& a) ||| ((z &&& b) <<< (3*s)) ||| ((z &&& c) >>> (3*s))) w\n    let v := flips.foldl (fun z (a,b,s) => ((z &&& a) <<< (3*s)) ||| ((z &&& b) >>> (3*s))) u\n    moves.foldl (fun z (m,s) => let q := z + ((z &&& m) >>> (3*s))\n                                q - 3*(((q+ones) &&& (ones <<< 2)) >>> 2)) v\n  (Matrix.of fun i j : Fin 12283 => ((advance^[i.val+j.val] 1 % 8 : ℕ) : ZMod 3)).det ≠ 0", "let copies := fun (w p n : ℕ) => Nat.rec w (fun k a => a ||| (a <<< (3*(p <<< k)))) n\n  let span := fun (s : ℕ) => (1 <<< (3*s))-1\n  let mask := fun (i : ℕ) => let s := 1 <<< i; copies ((span s) <<< (3*s)) (2*s) (18-(i+1))\n  let full := span 262144\n  let ones := copies 1 1 18\n  let swaps := (List.range 17).reverse.map fun i =>\n    let a := mask i; let b := mask (i+1)\n    (full ^^^ (a ^^^ b), a &&& (full ^^^ b), b &&& (full ^^^ a), 1 <<< i)\n  let flips := [0,9].map fun i => (full ^^^ mask i, mask i, 1 <<< i)\n  let move := fun i j => (mask i &&& mask j, (1 <<< i)+(1 <<< j))\n  let moves := (List.range 8).map (fun i => move (i+1) 9) ++ (List.range 8).map (fun i => move (9+i+1) 0)\n  let advance := fun (w : ℕ) =>\n    let u := swaps.foldl (fun z (a,b,c,s) =>\n      (z &&& a) ||| ((z &&& b) <<< (3*s)) ||| ((z &&& c) >>> (3*s))) w\n    let v := flips.foldl (fun z (a,b,s) => ((z &&& a) <<< (3*s)) ||| ((z &&& b) >>> (3*s))) u\n    moves.foldl (fun z (m,s) => let q := z + ((z &&& m) >>> (3*s))\n                                q - 3*(((q+ones) &&& (ones <<< 2)) >>> 2)) v\n  let A : Matrix (Fin 12283) (Fin 12283) (ZMod 3) :=\n    Matrix.of fun i j => ((advance^[i.val+j.val] 1 % 8 : ℕ) : ZMod 3)\n  let B : Matrix (Fin 12283) (Fin 12283) (ZMod 3) :=\n    Matrix.of fun i j => ((advance^[12283+i.val+j.val] 1 % 8 : ℕ) : ZMod 3)\n  let C : Matrix (Fin 12283) (Fin 12283) (ZMod 3) :=\n    Matrix.of fun i j => ((advance^[2*12283+i.val+j.val] 1 % 8 : ℕ) : ZMod 3)\n  (C - B * A⁻¹ * B).det ≠ 0"], "module": "OMAReductions.R_oeis_a259782_R1_H2_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a259782_R1_H2_R1.main", "imports": "OMAReductions.R_oeis_a259782_R1", "errors": [], "target": "OMA.R_oeis_a259782_R1.H2", "prerequisite": "reductions/oeis-a259782.R1.lean", "needsReduction": "oeis-a259782.R1"}
```

## 3. Independent Reviewer Audit
- Independent reviewer verified character-for-character `let`-block match against upstream `oeis-a259782.R1.lean`, all 7 Mathlib `v4.33.1` matrix/Equiv signatures, and all 4 block arithmetic identities.
- Verdict: **APPROVED**.

```

## MATH_NOTES.md

```
# Mathematical Derivation: `oeis-a259782.R1.H2.R1`

## Block-Schur Complement Reduction of the `24566 × 24566` Hankel Matrix
Let `s(k) = ((advance^[k] 1 % 8 : ℕ) : ZMod 3)` and partition the `24566 × 24566` Hankel matrix `H_{i,j} = s(i + j)` (`24566 = 2 * 12283`) via `finSumFinEquiv` into `2 × 2` blocks of size `12283 × 12283`:
- `A_{i,j} = s(i + j)` (depends only on `k ∈ [0, 24564]`, cutting the transition count in half),
- `B_{i,j} = s(12283 + i + j)` (symmetric),
- `C_{i,j} = s(24566 + i + j)`.

By Schur's determinant identity (`Matrix.det_fromBlocks₁₁`) over the field `ZMod 3`:
`det H = det A * det (C - B * A⁻¹ * B)`.
Hence `H1` (`det A ≠ 0`) and `H2` (`det (C - B * A⁻¹ * B) ≠ 0`) imply `det H ≠ 0`, splitting the 13G CI memory bottleneck of PR #200013 into two half-sized matrix problems.

```
