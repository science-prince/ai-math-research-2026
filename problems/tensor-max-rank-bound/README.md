# 复张量的最大秩不超过一般秩的两倍

**贡献类型：已有 Lean 证明的实质缩短。** 这不是原问题的新解。平台题目 ID：`Arxiv.0805.3777.isMaxRank_le_two_mul_isGenericRank`。

## 题目与先前工作

固定复张量形状。若存在一个稠密开集 $U$，上面所有张量的 CP 秩均为 $r$，且最大秩为 $R$，则 $R\le 2r$。这里不计算任何特定形状的秩，也不证明所有形状都存在一般秩。

- 原题：题库源为 Friedland 的 [arXiv:0805.3777](https://arxiv.org/abs/0805.3777)；本上界对应 Blekherman–Teitler 的 [On maximum, typical and generic ranks, Theorem 1](https://arxiv.org/abs/1402.2371)。
- [Left to Solve 题页](https://lefttosolve.com/p/Arxiv.0805.3777.isMaxRank_le_two_mul_isGenericRank) · [固定版形式化题面](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Arxiv/0805.3777/TensorRank.lean#L329) · [已合入的比较基线](https://github.com/lefttosolve2/open-math-agents/blob/5ebb0186b9308dcb503631380b054f15db121fc7/proofs/Arxiv.0805.3777.isMaxRank_le_two_mul_isGenericRank.lean)。

站方首证署名 [@Genbox（#560）](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/560)。基线将反射后的集合视为开集，先单独证明映射连续，再从稠密开集取一点以构造原像非空的见证。

## 证明方法与差别

取达到最大秩的张量 $T$。仿射反射 $e(X)=T-X$ 是直积拓扑上的同胚，因而是开映射。由 $U$ 稠密，$e^{-1}(U)$ 也稠密，故它和非空开集 $U$ 相交。交点 $X$ 与 $e(X)$ 的秩都等于 $r$；将二者的分解合并，得到 $T=e(X)+X$ 的秩至多 $r+r$。

## 验证

- 站方 `prooflen.py` 的字符口径（去注释与空白）：708 → 564，减少 144 字符（20.34%）。
- **本地验证通过。** Lean 4.33.1 保留原 import 与精确 `type_of%`；根命名空间 guard 通过。公理仅有 `Classical.choice`、`Quot.sound`、`propext`。
- 核验证据：[`local-exact-verdict.json`](verification/local-exact-verdict.json)（含证明 SHA-256）与 [`original-import.log`](verification/original-import.log)。本地通过不等于站方验收。
- 依赖：Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。
- 上游单文件提交：[Left to Solve PR](https://github.com/lefttosolve2/open-math-agents/pull/99350)；手动短证明通道（`Lease: none`）。

## 许可

Lean 贡献遵循 Left to Solve 的 [Apache License 2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE) 及 [NOTICE](https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE)；保留已有证明的贡献者署名。原论文和 Lean 题面另归其作者。

## 提交与复查

- [Left to Solve 题页](https://lefttosolve.com/p/Arxiv.0805.3777.isMaxRank_le_two_mul_isGenericRank) · [上游证明 PR](https://github.com/lefttosolve2/open-math-agents/pull/99350)。
- Lean 4.33.1；Formal Conjectures 固定提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；提交文件 Git blob `636be53ec633c0c0792910cde0ee0599cebda504`。
- 本地以原 import 和根命名空间目标检查成功；依赖公理：Classical.choice、Quot.sound、propext。这不是上游审核回执，正式结果见上游 PR 的 `check-proof`。
- 使用[该版本官方复查说明](https://github.com/lefttosolve2/open-math-agents/blob/1bef1e91e4f8991bcf20b11bd7a802dd0a7eceb3/VERIFY.md)设置 Lean 环境。把本目录的 [`proofs/Arxiv.0805.3777.isMaxRank_le_two_mul_isGenericRank.lean`](proofs/Arxiv.0805.3777.isMaxRank_le_two_mul_isGenericRank.lean) 复制到同版 checker 仓库的 `proofs/`，运行 `bash tools/check.sh 'proofs/Arxiv.0805.3777.isMaxRank_le_two_mul_isGenericRank.lean'`。复查保留原 import 与目标，不能用临时简化模型代替。
- Lean 文件按 Apache-2.0 分发；保留已有作者署名，见 `LICENSE` / `NOTICE`。

**English summary:** Use the affine reflection X ↦ T − X as a homeomorphism. The preimage of the dense rank-r stratum is dense, so it meets the original open stratum. The two tensors of rank r add to T. This replaces the explicit continuity proof and separate witness for the reflected open set.
