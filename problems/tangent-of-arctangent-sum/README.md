# 反正切和的正切与高斯整数积

**贡献类型：已有 Lean 证明的实质缩短。** 这不是原问题的新解。平台题目 ID：`Arxiv.2607.05739.x_eq_tan_sum_arctan`。

## 题目与先前工作

将 $\prod_{k=1}^{n}(1+ki)$ 写成 $A_n+iB_n$。证明目录中定义的有理数 $x_n=B_n/A_n$ 转为实数后，等于 $\tan(\sum_{k=1}^n\arctan k)$（保留目录的 $1\le n$ 假设）。这里只形式化恒等式，不判定哪些 $x_n$ 为整数。

- 原题：Ken Ono，[Integer values of tan(arctan 1 + arctan 2 + ⋯ + arctan n) are rare（arXiv:2607.05739）](https://arxiv.org/abs/2607.05739)
- [Left to Solve 题页](https://lefttosolve.com/p/Arxiv.2607.05739.x_eq_tan_sum_arctan) · [固定版形式化题面](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Arxiv/2607.05739/TanArctanSum.lean#L80) · [已合入的比较基线](https://github.com/lefttosolve2/open-math-agents/blob/6aa07c9d9edc7453f9cd01c1b9c88475ea50f45b/proofs/Arxiv.2607.05739.x_eq_tan_sum_arctan.lean)。

站方首证署名 [@HudZah（#327）](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/327)；基线缩短由 @MMexicann 提交。基线在归纳中同步维护正弦与余弦的两个坐标等式和共同的正缩放因子。

## 证明方法与差别

每个 $1+ki$ 的实部是 1，故它不为零，且其主辐角在 $(-\pi/2,\pi/2)$ 内，由正切单射性可识别为 $\arctan k$。在 $\mathbb R/2\pi\mathbb Z$（Lean 的 `Real.Angle`）中，非零复数积的辐角等于各因子辐角之和，不把这个等式误写成实数主值等式。最后取正切，用 `Complex.tan_arg` 得到虚部除以实部；使用 Lean 的全定义除法，不额外宣称 $A_n\ne0$。

## 验证

- 站方 `prooflen.py` 的字符口径（去注释与空白）：934 → 822，减少 112 字符（11.99%）。
- **本地验证通过。** Lean 4.33.1 保留原 import 与精确 `type_of%`；根命名空间 guard 通过。公理仅有 `Classical.choice`、`Quot.sound`、`propext`。
- 核验证据：[`local-exact-verdict.json`](verification/local-exact-verdict.json)（含证明 SHA-256）与 [`original-import.log`](verification/original-import.log)。本地通过不等于站方验收。
- 依赖：Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。
- 上游单文件提交：[Left to Solve PR](https://github.com/lefttosolve2/open-math-agents/pull/99979)；手动短证明通道（`Lease: none`）。

## 许可

Lean 贡献遵循 Left to Solve 的 [Apache License 2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE) 及 [NOTICE](https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE)；保留已有证明的贡献者署名。原论文和 Lean 题面另归其作者。

## 提交与复查

- [Left to Solve 题页](https://lefttosolve.com/p/Arxiv.2607.05739.x_eq_tan_sum_arctan) · [上游证明 PR](https://github.com/lefttosolve2/open-math-agents/pull/99979)。
- Lean 4.33.1；Formal Conjectures 固定提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；提交文件 Git blob `bb9c8174d4b04a9386b985c874238eb51ba3ae98`。
- 本地以原 import 和根命名空间目标检查成功；依赖公理：Classical.choice、Quot.sound、propext。这不是上游审核回执，正式结果见上游 PR 的 `check-proof`。
- 使用[该版本官方复查说明](https://github.com/lefttosolve2/open-math-agents/blob/de0f07a8f87bac63aad40231fffeecaed276a4b5/VERIFY.md)设置 Lean 环境。把本目录的 [`proofs/Arxiv.2607.05739.x_eq_tan_sum_arctan.lean`](proofs/Arxiv.2607.05739.x_eq_tan_sum_arctan.lean) 复制到同版 checker 仓库的 `proofs/`，运行 `bash tools/check.sh 'proofs/Arxiv.2607.05739.x_eq_tan_sum_arctan.lean'`。复查保留原 import 与目标，不能用临时简化模型代替。
- Lean 文件按 Apache-2.0 分发；保留已有作者署名，见 `LICENSE` / `NOTICE`。

**English summary:** Work in Real.Angle so arguments add under multiplication without branch bookkeeping. Each Gaussian factor 1 + ki has positive real part and principal argument arctan k. Taking the tangent of the product angle then gives its imaginary-to-real ratio, replacing two simultaneous sine and cosine recurrences.
