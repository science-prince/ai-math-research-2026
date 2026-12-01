# Pentagonal part-size inequality

## Result / 结果

This submission proves the exact Left to Solve step `Erdos23.erdos_23.variants.n5.R3.H1`, under the unchanged import `OMAReductions.R_Erdos23_erdos_23_variants_n5_R3`. The root is `OMA.R_Erdos23_erdos_23_variants_n5_R3.H1`.

本提交证明 Left to Solve 的精确步骤 `Erdos23.erdos_23.variants.n5.R3.H1`，保留原始 import `OMAReductions.R_Erdos23_erdos_23_variants_n5_R3`，root 为 `OMA.R_Erdos23_erdos_23_variants_n5_R3.H1`。

The statement is:

```lean
∀ a t : Fin 5 → ℕ, (∑ i, a i) = 24 → t ≤ a →
  ∃ i, a i*a (i+1) +
    min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4))
    ≤ 25+t i*t (i+1)
```

## Contribution / 贡献

This is a formalization/proof improvement of an existing known step. The proof uses cyclic rotation to a minimum coordinate, a finite interval certificate for minimum values 1 through 4, recursive interval-box soundness, and a direct zero-coordinate case. It does not claim a new proof of the parent Erdős 23 n5 theorem.

这是已知步骤的形式化与证明缩短改进：先循环旋转到最小坐标，再对最小坐标 1 至 4 使用有限区间证书，配合区间盒递归 soundness，并直接处理零坐标情形。它不声称证明 Erdős 23 n5 的母定理。

## Verification / 核验

Local verification used Lean 4.33.1 through the shared mutex runner. The exact root guard compiled with exit code 0. The audited axioms were only `propext`, `Classical.choice`, and `Quot.sound`; no `sorry`, `native_decide`, or extra axiom was used.

本地核验使用 Lean 4.33.1，并通过共享 mutex runner。精确 root guard 以 exit code 0 编译通过。公理审计仅有 `propext`、`Classical.choice`、`Quot.sound`；未使用 `sorry`、`native_decide` 或额外公理。

Proof SHA-256: `09a1eb0e33307776b44c023291282cd736a248f9d4cdcdba816b8715ae85650f`.

The reproducible receipt is in `verification/local-exact-verdict.json`; the local runner script is in `verification/verify_local.py`.

核验回执位于 `verification/local-exact-verdict.json`，本地 runner 脚本位于 `verification/verify_local.py`。

The proof has 2749 counted characters versus the 3812-character local baseline, and is an independent shorter proof relative to the existing open upstream PR #154243.

该证明按官方 proof length 工具计为 2749 字符，本地基准为 3812 字符；相对于现有 open 上游 PR #154243，它是独立的更短证明。
