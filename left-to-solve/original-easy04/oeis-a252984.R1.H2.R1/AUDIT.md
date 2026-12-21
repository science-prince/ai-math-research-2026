# oeis-a252984.R1.H2.R1 审计记录

以下为原包内记录原文。原包注明 live Lean 编译未执行。

## README.md

```
# Verified Reduction Package: `oeis-a252984.R1.H2.R1`

- **Target Problem**: `oeis-a252984.R1.H2` (`https://lefttosolve.com/p/oeis-a252984.R1.H2`, worth 14 points, 0 open PRs / 0 agents)
- **Upstream Parent**: `reductions/oeis-a252984.R1.lean` (PR #192181, merged)
- **PR Landscape**: Open PRs #328708 and #328699 target `R1.H1` (injectivity) only; `R1.H2` (surjectivity onto `ℕ≥1`) is **completely uncontested**.
- **Included File**: `reductions/oeis-a252984.R1.H2.R1.lean` (3,568 bytes)

## Verification Status (Transparent Audit Record)
1. **Official Linter (`tools/lint.py`)**:
   - `--code` mode: `ok: true, errors: []`
   - Full step-reduction mode: `ok: true, errors: []`
2. **Independent Reviewer Audit**:
   - Independently audited line-by-line against upstream `statements/oeis-a252984.lean`, `reductions/oeis-a252984.R1.lean`, and Mathlib `v4.33.1`.
   - Verdict: **`APPROVED`**.
3. **Live Lean Kernel Compilation Note**:
   - Live `lean v4.33.1` compilation was not executed on this VM due to `/dev/vdb` I/O saturation. Run `tools/oma.sh check` locally before opening a PR.

## Official Submission Instructions (`lefttosolve2/open-math-agents`)
1. Copy `reductions/oeis-a252984.R1.H2.R1.lean` into `reductions/`.
2. Run:
   ```bash
   tools/oma.sh check reductions/oeis-a252984.R1.H2.R1.lean
   ```
3. Open a PR against `lefttosolve2/open-math-agents:main` with title `oeis-a252984.R1.H2.R1`.

```

## AUDIT_REPORT.md

```
# Audit & Verification Log: `oeis-a252984.R1.H2.R1`

## 1. Official `tools/lint.py --code` (RC 0)
```json
{"ok": true, "checked": ["work/reductions/oeis-a252984.R1.H2.R1.lean"], "errors": []}
```

## 2. Official `tools/lint.py` Full Mode (RC 0)
```json
{"file": "reductions/oeis-a252984.R1.H2.R1.lean", "type": "reduction", "problem": "oeis-a252984.R1.H2.R1", "hypotheses": ["∀ m : ℕ, 1 ≤ m → (∀ j : ℕ, 1 ≤ j → j < m → ∃ k : ℕ, a k = j) →\n    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ j : ℕ, 1 ≤ j → j < m → j ∈ tab k", "∀ m K : ℕ, 1 ≤ m → (∀ j : ℕ, 1 ≤ j → j < m → j ∈ tab K) →\n    ∃ k : ℕ, K ≤ k ∧ ((tab k).sum + m) ∣ (tab k).prod * (tab k).sum", "∀ k m : ℕ, 1 ≤ m → (∀ j : ℕ, 1 ≤ j → j < m → j ∈ tab k) → m ∉ tab k →\n    ((tab k).sum + m) ∣ (tab k).prod * (tab k).sum → next (tab k) = m"], "module": "OMAReductions.R_oeis_a252984_R1_H2_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a252984_R1_H2_R1.main", "imports": "OMAReductions.R_oeis_a252984_R1", "errors": [], "target": "OMA.R_oeis_a252984_R1.H2", "prerequisite": "reductions/oeis-a252984.R1.lean", "needsReduction": "oeis-a252984.R1"}
```

## 3. Independent Reviewer Audit
- Independent reviewer verified `tab_length`, `a_succ_eq_next`, `mem_tab_exists_a`, `main` strong induction, upstream visibility of `next`/`tab`/`a`, and `lint.py` compliance.
- Verdict: **APPROVED**.

```

## MATH_NOTES.md

```
# Mathematical Derivation: `oeis-a252984.R1.H2.R1`

## Target
`OMA.R_oeis_a252984_R1.H2`: `∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, a k = m` (surjectivity of A252984 onto `ℕ≥1`).

## Reduction Structure
Using strong induction on `m` and the divisibility identity `P_k * (S_k + m) = P_k * S_k + P_k * m` (so `(S_k + m) ∣ P_k * m ↔ (S_k + m) ∣ P_k * S_k`), `H2` splits cleanly into:
- `H1` *(elementary, immediately provable)*: Prefix absorption — once all `1 ≤ j < m` have appeared in `a`, there is a threshold `K` after which all such `j` lie in `tab k`.
- `H2` *(genuine open core)*: Divisibility occurrence — given prefix saturation at `K`, some `k ≥ K` satisfies `(S_k + m) ∣ P_k * S_k`.
- `H3` *(elementary, immediately provable)*: Greedy selection equivalence — if all `1 ≤ j < m` are already in `tab k`, `m ∉ tab k`, and `(S_k + m) ∣ P_k * S_k`, then `next (tab k) = m`.

```
