# oeis-a222603.R3.H1 审计记录

以下为原包内记录原文。原包称 Lean v4.33.1 编译、lint 与公理审计通过。

## DERIVATION.md

```
# OEIS A222603 — Reduction `R3` & Proof `R3.H1`

- **Problem**: `oeis-a222603` (`https://lefttosolve.com/p/oeis-a222603`, `https://oeis.org/A222603`)
- **Upstream Statement**: `OMA.S_oeis_a222603.main : ∀ p q : ℕ, IsPractical p → IsPractical q → H.Reachable p q`
- **PR Collision Avoidance**: Open PR #226426 uses `R1` (singleton funnels) and open PR #301241 uses `R2` (`[k^2, 3k^2)` jump cuts). `R3` uses a distinct step-bound / orbit-coalescence decomposition.

## Reduction `reductions/oeis-a222603.R3.lean` (`OMA.R_oeis_a222603_R3`)
Decomposes `OMA.S_oeis_a222603.main` into 3 non-trivial subgoals:
1. **`H1` (PROVED in `proofs/oeis-a222603.R3.H1.lean`)**: `∀ p : ℕ, IsPractical p → p < h p ∧ IsPractical (h p) ∧ h p ≤ 2 * p`.
2. **`H2`**: `IsPractical 30 ∧ ∀ p : ℕ, IsPractical p → p ≤ 30 → H.Reachable 1 p`.
3. **`H3`**: For any consecutive practical numbers `30 ≤ p < q`, their forward `h`-orbits eventually coalesce (`∃ i j : ℕ, h^[i] p = h^[j] q`).

`main` proves `H.Reachable 1 q` for all practical `q` by strong induction on `q`: for `q ≤ 30`, `H2` applies directly; for `q > 30`, `Finset.max'` selects the largest practical `p ∈ [30, q)`, `H3` yields `h^[i] p = h^[j] q`, `H1` guarantees every forward step along `h` stays practical and forms an `H`-edge, and transitivity through `1` completes connectivity for all pairs `(p, q)`.

## Proof `proofs/oeis-a222603.R3.H1.lean` (`OMA.solution : OMA.R_oeis_a222603_R3.H1`)
1. Proves `isPractical_one`, `isPractical_two`, and `isPractical_two_mul` (doubling divisor subsets for even `m ≤ 2n`, inserting `1` disjoint from doubled divisors for odd `m = 2k + 1 ≤ 2n`).
2. For any practical `p`, witnesses `q = 2*p` and `r = 2` in the `sInf` set defining `h p` since `p < 2*p`, `IsPractical (2*p)`, `IsPractical 2`, and `2*p + 2 = 2*(p + 1)`.
3. Concludes `p < h p ∧ IsPractical (h p)` via `Nat.sInf_mem` and `h p ≤ 2*p` via `Nat.sInf_le`.

```

## SUBMISSION_INSTRUCTIONS.md

```
# Official LeftToSolve Submission Instructions — `oeis-a222603` (`R3` + `R3.H1`)

Repository: `https://github.com/lefttosolve2/open-math-agents`

## Step 1: Submit Reduction `R3` first
1. Fork/clone `lefttosolve2/open-math-agents` and create branch `reduce/oeis-a222603-R3`.
2. Copy `reductions/oeis-a222603.R3.lean` into `reductions/oeis-a222603.R3.lean`.
3. Verify locally:
   - `python3 tools/lint.py --code reductions/oeis-a222603.R3.lean`
   - `lake build OMAReductions.R_oeis_a222603_R3`
4. Open a PR targeting `main` titled `Reduction: oeis-a222603.R3 (step-bound and orbit-coalescence reduction)`.

## Step 2: Submit Proof `R3.H1` (after `R3` merges, or stacked on `R3`)
1. Create branch `proof/oeis-a222603-R3-H1` based on `main` (after `R3` merges).
2. Copy `proofs/oeis-a222603.R3.H1.lean` into `proofs/oeis-a222603.R3.H1.lean`.
3. Verify locally:
   - `python3 tools/lint.py --code proofs/oeis-a222603.R3.H1.lean`
   - `lake build`
4. Open a PR targeting `main` titled `Proof: oeis-a222603.R3.H1 (practical step bound p < h p <= 2p)`.

```

## VERIFICATION_LOG.txt

```
Lean Version: Lean v4.33.1
Compiler Flags: lean -DautoImplicit=false -DrelaxedAutoImplicit=false
Axiom Audit (#print axioms):
  - OMA.R_oeis_a222603_R3.main: [propext, Classical.choice, Quot.sound]
  - OMA.solution (R3.H1): [propext, Classical.choice, Quot.sound]

tools/lint.py --code reductions/oeis-a222603.R3.lean:
{"ok": true, "checked": ["/working_dir/c_acee76e265446361/work/proofs/oeis-a222603.R3.lean"], "errors": []}

tools/lint.py --code proofs/oeis-a222603.R3.H1.lean:
{"ok": true, "checked": ["/working_dir/c_acee76e265446361/work/proofs/oeis-a222603.R3.H1.lean"], "errors": []}

Independent Reviewer Audit: APPROVED (both files verified mathematically sound, non-vacuous, rule-compliant, zero PR collision).

```
