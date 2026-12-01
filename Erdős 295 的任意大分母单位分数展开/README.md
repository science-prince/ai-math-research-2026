# Erdős 295：分母任意大的单位分数展开

平台 ID：`Erdos295.exists_k` · 已解变体的短证明，不是新解。

## 原题与既有证明

[主问题 #295](https://www.erdosproblems.com/295)研究单位分数和为 1 时所需的最少项数；本次只处理它的教材级辅助引理：对每个自然数 $N$，可选严格递增的有限分母 $n_i\ge N$，使 $\sum_i 1/n_i=1$。不涉及最少项数的渐近猜想。最早的 Left to Solve 形式化为 [eitanteperman，#343](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/343)；基线为 jacklarmer 修订后的版本。

## 方法与区别

令 $M=\max(N,2)$。对平移后的调和级数，用不收敛于有限和推出部分和趋于无穷，选最小的 $k$ 使加上 $1/(M+k)$ 后首次达到或超过 1。此前的前缀和严格小于 1，余量 $r$ 满足 $0<r\le 1/(M+k)$。对余量 $a/b$ 取 $d=\lceil b/a\rceil$，扣去 $1/d$ 后得到 $(ad-b)/(bd)$；新分子非负且严格小于 $a$。余量为零时用空集，因而非零情形只需一种递推。归纳时下一个分母严格大于本次的 $d$；首个贪心分母至少为 $M+k$，不与前缀重合。最后把有限集按大小枚举，并将有理数等式提升到实数。

旧证用 $[M,2M)$ 与 $[2M,4M)$ 两段的显式下界来获得越过 1 的上界，并另作余量恰好被一个单位分数吸收的分支。新证用移位调和级数的库引理与统一的分子下降，且直接在前缀长度上取最小值。

## 计量与验证

- [平台题目](https://lefttosolve.com/p/Erdos295.exists_k)；[改写前的 `main` 基线](https://github.com/lefttosolve2/open-math-agents/blob/692b091aa57ed3481e772b908fc2ca2daaf49fbe/proofs/Erdos295.exists_k.lean)；完整署名与提交见 `verification/provenance.json`。
- 按 `tools/prooflen.py` 忽略注释和空白计数：**2999 → 2525**，少 474 字符（15.81%）。
- 核验范围：Lean 4.33.1、Formal Conjectures 固定版本 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。以本题 `verification/official-verdict.json`、`official-import.log` 为准；本地结果和平台回执分开记录。

- 已在 Left to Solve 提交 [PR #91234](https://github.com/lefttosolve2/open-math-agents/pull/91234)，仅改该题 Lean 文件。投稿依据为 Lean 4.33.1 的固定定义 MathOnly 主体核验，不等同于原 import / root guard 通过。投稿时基线见 `verification/upstream-pr.json`，后续状态见 `verification/upstream-live-status.json`。

## 许可

Lean 文件依 [Left to Solve 仓库的 Apache-2.0 许可](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE)发布；保留旧版作者署名与来源。题目声明来自 Formal Conjectures，按其 Apache-2.0 许可引用。本次署名指 Lean 形式化短证，不改动数学结果的作者归属。

## 提交与复查

- [Left to Solve 题页](https://lefttosolve.com/p/Erdos295.exists_k) · [上游证明 PR](https://github.com/lefttosolve2/open-math-agents/pull/91234)。
- Lean 4.33.1；Formal Conjectures 固定提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；提交文件 Git blob `e05b93eb63c223741bd4587d51c064274eb00a52`。
- Left to Solve [官方 `check-proof`](https://github.com/lefttosolve2/open-math-agents/actions/runs/46264706411) 已检验原 import 与根命名空间目标，回执为 `accepted`；依赖公理：propext、Classical.choice、Quot.sound。这是站方验证，不冒充本机复现；验收不等于合并。
- 使用[该版本官方复查说明](https://github.com/lefttosolve2/open-math-agents/blob/bf4652f05ff98a71dea0d56575032595be1db17b/VERIFY.md)设置 Lean 环境。把本目录的 [`proofs/Erdos295.exists_k.lean`](proofs/Erdos295.exists_k.lean) 复制到同版 checker 仓库的 `proofs/`，运行 `bash tools/check.sh 'proofs/Erdos295.exists_k.lean'`。复查保留原 import 与目标，不能用临时简化模型代替。
- Lean 文件按 Apache-2.0 分发；保留已有作者署名，见 `LICENSE` / `NOTICE`。

**English summary:** Use divergence of the shifted harmonic series to find the first crossing of one, and descend uniformly on the remainder numerator using the empty sum as the zero case.
