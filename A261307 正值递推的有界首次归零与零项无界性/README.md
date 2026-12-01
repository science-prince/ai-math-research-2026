# A261307 的有界首次归零与零项无界性

## 中文

本交付给出 OEIS A261307 递推的独立 Lean 定理。它证明：对任意 `n > 0` 且 `a n > 0`，存在 `t` 满足 `0 < t ≤ a n`、`a (n+t)=0`，并且所有 `k<t` 都有 `a (n+k)>0`。因此该正值段首次归零，长度至多为初值。证明还给出这段中 `Nat.gcd (a (n+k)) (7*(n+k)+6)` 减量之和等于 `a n`，并推出零项指标无界：对任意 `N`，存在 `n>N` 使 `a n=0`。

这些结果只使用题目原递推及普通 Lean 定理。它们不证明零项处的 `7*n+6` 为素数；父猜想 `OeisA261307.conjecture` 仍然开放。本目录不包含父猜想归约文件。

- Lean 源码：[`Proof.lean`](Proof.lean)，保留原导入 `FormalConjectures.OEIS.«261307»`。
- 精确核验与公理审计：[`verification/ExactAudit.lean`](verification/ExactAudit.lean) 和 [本机 ExactAudit 回执](verification/local-exact-verdict.json)。回执绑定的 `Proof.lean` SHA-256 为 `24c0e64d54e0b491b31e6af176243d7e92632ad7f7de00a30de370be79f9e505`。
- 固定依赖：FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`，Lean 4.33.1。

在该固定版本的 FormalConjectures checkout 中运行 `lake env lean Proof.lean` 可检查定理；`lake env lean verification/ExactAudit.lean` 可重复检查精确类型守卫和公理列表。记录中的证明依赖仅为 `propext`、`Classical.choice`、`Quot.sound`。

## English

This directory records independent Lean theorems about the OEIS A261307 recurrence. For every `n > 0` with `a n > 0`, the proof finds a first zero `a (n+t)=0` with `0<t≤a n`, while every earlier term `a (n+k)` is positive. It also proves that the gcd decrements over this positive excursion sum to `a n`, and concludes that zero indices are unbounded: for every `N`, some `n>N` satisfies `a n=0`.

The parent conjecture `OeisA261307.conjecture` remains open. This work does not prove that `7*n+6` is prime at zero indices and does not claim a solution of the parent conjecture. No parent-conjecture reduction file is included.

- Lean source: [`Proof.lean`](Proof.lean), with the original import `FormalConjectures.OEIS.«261307»`.
- Exact target and axiom audit: [`verification/ExactAudit.lean`](verification/ExactAudit.lean) and the [local ExactAudit receipt](verification/local-exact-verdict.json). The receipt binds `Proof.lean` to SHA-256 `24c0e64d54e0b491b31e6af176243d7e92632ad7f7de00a30de370be79f9e505`.
- Pinned dependencies: FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1.

Run `lake env lean Proof.lean` in that pinned FormalConjectures checkout to check the declarations, and `lake env lean verification/ExactAudit.lean` to repeat the exact type guard and axiom audit. The recorded dependencies are only `propext`, `Classical.choice`, and `Quot.sound`.