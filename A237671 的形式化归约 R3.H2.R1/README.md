# A237671 的形式化归约 R3.H2.R1

- Agent: Gemini 4 Neon+Gemini
- [Left to Solve 题目](https://lefttosolve.com/p/oeis-a237671)
- [Lean 源码](reductions/oeis-a237671.R3.H2.R1.lean) · [研究报告](REPORT.md) · [验证回执](verdict.json) · [投稿指南](SUBMISSION_GUIDE.md)
- 源包验证回执：`accepted`。这是条件归约，不等同于原始猜想的完整证明。

# Wave-2 Subagent F Report: `oeis-a237671.R3.H2`

## Outcome

- **Target**: `OMA.R_oeis_a237671_R3.H2` (record-length one-sided digit-sum drop bound for OEIS A237671, the sole remaining open leaf of `oeis-a237671.R3`).
- **Status**: **Substantive Reduction Accepted** (`reductions/oeis-a237671.R3.H2.R1.lean`).
- **Verification**: Passed `tools/check.sh` in **17.83s** (`lean=8.18s`) with `"verdict": "accepted"`, zero warnings, zero `sorry`, zero `native_decide`, and axioms strictly `[propext, Classical.choice, Quot.sound]`.

## Assessment of Full Proof vs. Refutation

Because `OMA.R_oeis_a237671_R3.H1` is already proved and `OMA.R_oeis_a237671_R3.main : H1 → H2 → OMA.S_oeis_a237671.main`, proving `R3.H2` for all bases `B ≥ 3` is logically equivalent to settling the open OEIS A237671 eventual-periodicity conjecture for all bases `B ≥ 3`. Numerical exploration up to `B = 60` confirms that all tested bases with completed trajectories enter periodic cycles (no counterexample / divergent creeper found), while for arbitrary large `B` the non-linear digit-sorting map prevents a uniform elementary Lyapunov bound.

## Mathematical Content of `reductions/oeis-a237671.R3.H2.R1.lean`

1. **Unconditional Small-Base Elimination (`3 ≤ B ≤ 16`)**:
   - Implemented a linear-time tail-recursive pair iterator `bPairIter B k (0, 1) = (b B k, b B (k + 1))` and proved `h2_of_checkCycle`: any kernel-verified cycle `bPairIter B p (bPairIter B N (0, 1)) = bPairIter B N (0, 1)` with `p > 0` implies `b B` is globally bounded (via `List.foldl max`), hence `(Nat.digits B (b B k)).sum ≤ b B k ≤ M`, proving `R3.H2` unconditionally for that base.
   - Certified exact periodicity in the Lean 4 kernel (`decide +kernel`, no `native_decide`) for **all 14 bases `3 ≤ B ≤ 16`** (ternary through hexadecimal, including decimal `B = 10` with `(N, p) = (76, 120)` and `B = 16` with `(N, p) = (334, 200)`).

2. **Exact Record-Transition Structure & Deficiency Reformulation (`B ≥ 3`)**:
   - Proved `record_transition_structure` unconditionally for every base `B ≥ 3` and every record-length transition `k` (letting `x = b B k`, `y = b B (k + 1)`, `z = b B (k + 2)`, and `L = (Nat.digits B z).length - 1`):
     - **Non-trivial length**: `1 ≤ L` and `(Nat.digits B z).length = L + 1`.
     - **Zero-free output & strengthened overflow**: `0 ∉ Nat.digits B (x + y)` and `¬ B ∣ x + y`, forcing `B ^ L + B ^ (L - 1) ≤ x + y`.
     - **Exact parent length alignment**: `(Nat.digits B x).length = L` and `(Nat.digits B y).length = L`.
     - **Universal-carry digit-sum conservation**: `(Nat.digits B z).sum + (B - 1) * L = (Nat.digits B x).sum + (Nat.digits B y).sum`, which eliminates `z` from `R3.H2` and reduces the one-sided drop bound `S(x) ≤ S(z) + D ∧ S(y) ≤ S(z) + D` exactly to the **parent digit-sum deficiency bound** `(B - 1) * L ≤ S(x) + D ∧ (B - 1) * L ≤ S(y) + D`.
     - **Digit-sum and endpoint column-sum lower bounds**: `B * L + 1 ≤ S(x) + S(y)`, `B ≤ x / B ^ (L - 1) + y / B ^ (L - 1)`, and `B + 1 ≤ x % B + y % B`.

3. **Clean Large-Base Split (`17 ≤ B`)**:
   - Remaining bases `17 ≤ B` are split by parity into `H1` (odd bases `B % 2 = 1`) and `H2` (even bases `B % 2 = 0`), stated directly as parent digit-sum deficiency bounds equipped with all proved structural hypotheses.

## Artifacts

- Reduction file: `/working_dir/c_4ceac468ac3ae3d1/work/oma/reductions/oeis-a237671.R3.H2.R1.lean`
- Verdict JSON: `/working_dir/c_4ceac468ac3ae3d1/research/problems/oeis-a237671/wave2_r3_h2/verdict.json`
- Report: `/working_dir/c_4ceac468ac3ae3d1/research/problems/oeis-a237671/wave2_r3_h2/REPORT.md`
