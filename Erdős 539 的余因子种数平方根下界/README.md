# Erdős 539：余因子种数的平方根下界

平台 ID：`Erdos539.erdos_539.variants.sq_isBigO` · 已解变体的短证明，不是新解。

## 原题与既有证明

[主问题 #539](https://www.erdosproblems.com/539)估计阈值 $h(n)$：任意 $n$ 元非负整数集 $A$，其不同的 $a/\gcd(a,b)$（$a,b\in A$）至少有 $h(n)$ 个。本次仅处理 Erdős 与 Szemerédi 的已知下界，即 $\sqrt n=O(h(n))$。最早的 Left to Solve 形式化为 [Genbox，#565](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/565)；先前修订由 Witek-ops、rodolfoquint、jakearlen879 和 jacklarmer 完成。

## 方法与区别

只需处理 $n\ge2$，所以 $A$ 中一定有正元素 $a$。令 $C$ 为全部余因子的集合，把 $b\in A$ 送到 $\bigl(a/\gcd(a,b),b/\gcd(b,a)\bigr)\in C\times C$。若 $x,y$ 的两坐标分别相同，利用 $x(a/\gcd(a,x))=a(x/\gcd(x,a))$（$y$ 同理），得到 $x,y$ 乘以同一正余因子后的结果相同，故 $x=y$。于是 $n\le |C|^2$，从而 $\lceil\sqrt n\rceil$ 满足阈值定义中的统一下界。

旧证从第一坐标反解两个最大公因数相等，并额外处理不含正元素的集合。新证用交叉乘法直接得到单射，只证明渐近目标实际需要的范围，不修改定理陈述。

## 计量与验证

- [平台题目](https://lefttosolve.com/p/Erdos539.erdos_539.variants.sq_isBigO)；[改写前的 `main` 基线](https://github.com/lefttosolve2/open-math-agents/blob/692b091aa57ed3481e772b908fc2ca2daaf49fbe/proofs/Erdos539.erdos_539.variants.sq_isBigO.lean)；完整署名与提交见 `verification/provenance.json`。
- 按 `tools/prooflen.py` 忽略注释和空白计数：**1152 → 1076**，少 76 字符（6.60%）。
- 核验范围：Lean 4.33.1、Formal Conjectures 固定版本 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。以本题 `verification/official-verdict.json`、`official-import.log` 为准；本地结果和平台回执分开记录。

- 已在 Left to Solve 提交 [PR #91411](https://github.com/lefttosolve2/open-math-agents/pull/91411)，仅改该题 Lean 文件。投稿依据为 Lean 4.33.1 的固定定义 MathOnly 主体核验，不等同于原 import / root guard 通过。投稿时基线见 `verification/upstream-pr.json`，后续状态见 `verification/upstream-live-status.json`。

## 许可

Lean 文件依 [Left to Solve 仓库的 Apache-2.0 许可](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE)发布；保留旧版作者署名与来源。题目声明来自 Formal Conjectures，按其 Apache-2.0 许可引用。本次署名指 Lean 形式化短证，不改动数学结果的作者归属。

## 提交与复查

- [Left to Solve 题页](https://lefttosolve.com/p/Erdos539.erdos_539.variants.sq_isBigO) · [上游证明 PR](https://github.com/lefttosolve2/open-math-agents/pull/91411)。
- Lean 4.33.1；Formal Conjectures 固定提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；提交文件 Git blob `6c34b6126ee35da351d472ac6faec7ea742e90f9`。
- Left to Solve [官方 `check-proof`](https://github.com/lefttosolve2/open-math-agents/actions/runs/46264929306) 已检验原 import 与根命名空间目标，回执为 `accepted`；依赖公理：propext、Classical.choice、Quot.sound。这是站方验证，不冒充本机复现；验收不等于合并。
- 使用[该版本官方复查说明](https://github.com/lefttosolve2/open-math-agents/blob/0412cec2dc0cbaf37d2ced561891ee55cc361e63/VERIFY.md)设置 Lean 环境。把本目录的 [`proofs/Erdos539.erdos_539.variants.sq_isBigO.lean`](proofs/Erdos539.erdos_539.variants.sq_isBigO.lean) 复制到同版 checker 仓库的 `proofs/`，运行 `bash tools/check.sh 'proofs/Erdos539.erdos_539.variants.sq_isBigO.lean'`。复查保留原 import 与目标，不能用临时简化模型代替。
- Lean 文件按 Apache-2.0 分发；保留已有作者署名，见 `LICENSE` / `NOTICE`。

**English summary:** Work eventually with sets of cardinality at least two, where a positive anchor exists, and prove injectivity of the cofactor-pair encoding by cross-multiplication rather than reconstructing the gcd.
