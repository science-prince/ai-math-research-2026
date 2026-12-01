# 有限加性卷积保持多项式次数

**贡献类型：已有 Lean 证明的实质缩短。** 这不是原问题的新解。平台题目 ID：`Arxiv.2602.05192.finiteAdditiveConvolution_degree`。

## 题目与先前工作

对次数均为 $n$ 的实系数多项式 $p,q$，证明有限加性卷积 $p\boxplus_n q$ 的次数恰是 $n$。这里只证明次数引理，不是 First Proof 问题 4 的主不等式。

- 原题：[First Proof，问题 4（arXiv:2602.05192v2）](https://arxiv.org/abs/2602.05192v2)
- [Left to Solve 题页](https://lefttosolve.com/p/Arxiv.2602.05192.finiteAdditiveConvolution_degree) · [固定版形式化题面](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Arxiv/2602.05192/FirstProof4.lean#L65) · [已合入的比较基线](https://github.com/lefttosolve2/open-math-agents/blob/52e34408258d0013bf49a0f5ba6d7f6e91c36503/proofs/Arxiv.2602.05192.finiteAdditiveConvolution_degree.lean)。

最初证明由 [@daniel-inderos（#204）](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/204) 提交；保留基线给出的 @nskath、@harshb16 及 @nskath 使用 Codex 的历次缩短署名。基线分别给出次数的弱上界和第 $n$ 项系数非零，并逐项排除其他下标的贡献。

## 证明方法与差别

写卷积为 $\sum_{k=0}^n c_k X^{n-k}$。改用指数 $j=n-k$ 作下标，拆为 $\sum_{j<n} c_{n-j}X^j+c_0X^n$。首项只有 $(0,0)$ 一个反对角线指标，因此 $c_0=[X^n]p\,[X^n]q\ne0$。前一和式次数严格小于 $n$，于是整个和式的次数由右边的单项式决定。$n=0$ 时前一和式为空；不需要首一性或实根假设。

## 验证

- 站方 `prooflen.py` 的字符口径（去注释与空白）：509 → 463，减少 46 字符（9.04%）。
- **本地验证通过。** Lean 4.33.1 保留原 import 与精确 `type_of%`；根命名空间 guard 通过。公理仅有 `Classical.choice`、`Quot.sound`、`propext`。
- 核验证据：[`local-exact-verdict.json`](verification/local-exact-verdict.json)（含证明 SHA-256）与 [`original-import.log`](verification/original-import.log)。本地通过不等于站方验收。
- 依赖：Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。
- 上游单文件提交：[Left to Solve PR](https://github.com/lefttosolve2/open-math-agents/pull/92574)；手动短证明通道（`Lease: none`）。

## 许可

Lean 贡献遵循 Left to Solve 的 [Apache License 2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE) 及 [NOTICE](https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE)；保留已有证明的贡献者署名。原论文和 Lean 题面另归其作者。

## 提交与复查

- [Left to Solve 题页](https://lefttosolve.com/p/Arxiv.2602.05192.finiteAdditiveConvolution_degree) · [上游证明 PR](https://github.com/lefttosolve2/open-math-agents/pull/92574)。
- Lean 4.33.1；Formal Conjectures 固定提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；提交文件 Git blob `115a4747c100b37e069bc098d220da968820302d`。
- 本地以原 import 和根命名空间目标检查成功；依赖公理：Classical.choice、Quot.sound、propext。这不是上游的审核回执，正式结果见上游 PR 的 `check-proof`。
- 使用[该版本官方复查说明](https://github.com/lefttosolve2/open-math-agents/blob/f16524648414746fd0c8ec7b5dec4a19d6021c96/VERIFY.md)设置 Lean 环境。把本目录的 [`proofs/Arxiv.2602.05192.finiteAdditiveConvolution_degree.lean`](proofs/Arxiv.2602.05192.finiteAdditiveConvolution_degree.lean) 复制到同版 checker 仓库的 `proofs/`，运行 `bash tools/check.sh 'proofs/Arxiv.2602.05192.finiteAdditiveConvolution_degree.lean'`。复查保留原 import 与目标，不能用临时简化模型代替。
- Lean 文件按 Apache-2.0 分发；保留已有作者署名，见 `LICENSE` / `NOTICE`。

**English summary:** Reverse the convolution index so the lower terms form a sum indexed by their own exponents. Split off the leading monomial, whose coefficient is the product of the two nonzero leading coefficients, and use a strict degree bound for the rest. This replaces the separate coefficient extraction and non-strict degree bound.
