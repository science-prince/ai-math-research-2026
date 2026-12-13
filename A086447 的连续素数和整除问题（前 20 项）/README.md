# A086447 的连续素数和整除问题（前 20 项）

记 $p_n$ 为第 $n$ 个素数，$p_1=2$。给定 $1\le n\le20$，求最小正整数 $k$，使得

$$p_n\mid S_n(k),\qquad S_n(k)=\sum_{i=1}^k p_{n+i}.$$

下表给出已经在 [OEIS A086447](https://oeis.org/A086447) 中列出的前 20 项。本目录提供它们的 Lean 最小性证明，并由此推出 [Left to Solve 的 H1](https://lefttosolve.com/p/oeis-a086447.R1.H1)。原问题对所有正整数的存在性仍需处理 $n>20$ 的 H2。

| $n$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| $k$ | 2 | 2 | 6 | 6 | 6 | 6 | 4 | 8 | 4 | 30 |
| $n$ | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
| $k$ | 7 | 31 | 37 | 67 | 22 | 60 | 46 | 38 | 69 | 13 |

## 如何核验最小性

以 $n=3$ 为例，$p_3=5$。从 7 开始的六个部分和依次为 7、18、31、48、67、90，模 5 的余数为 2、3、1、3、2、0，因此最小长度为 6。全部 20 组数据中，$n+k$ 的最大值为 88，在 $n=19$ 时取到。此时 $S_{19}(69)=17621=67\cdot263$。

[单文件证明](oeis-a086447.R1.H1.lean) 把有限计算分为两步。

1. `A086447.lookup` 从 0 到 457 筛选素数。对每个有关下标 $m$，内核检查所得值本身是素数，并且严格小于它的素数恰有 $m-1$ 个。由 `Nat.nth_count`，查表得到的值等于原题用 `Nat.nth Nat.Prime (m - 1)` 定义的第 $m$ 个素数。
2. `A086447.earliest` 验证 $k_n>0$、$n+k_n\le88$，并检查每个 $1\le j\le k_n$ 的整除条件当且仅当 $j=k_n$ 成立。第一步把这一计算结果转回原题。取 $j=k_n$ 就得到 `OMA.solution` 所要求的存在性。

两个有限检查都用 `decide +kernel`。单独的[试除计算](witnesses.py)逐项累加至第一次整除，产生的[见证表](witnesses.csv)列出了素数、最小长度、最后一项下标、和与商。该脚本不参与 Lean 证明。

## 复现与来源

在独立 Linux 环境中准备固定版本 Lean 4.33.1 和相应 Mathlib 缓存后，从本目录运行 `bash verify.sh`。本目录的两个导入模块逐字节保留了 [固定的上游提交](https://github.com/lefttosolve2/open-math-agents/tree/12d6c2a44d4645e33ef0ae58e748b42de086f00d) 中的原陈述和归约。脚本先核对 [SHA-256](sources.sha256)，检查根命名空间目标及展开式，并分别审计最小性和 H1 使用的公理。允许的标准公理为 `propext`、`Classical.choice`、`Quot.sound`。原文件 `OMAStatements/S_oeis_a086447.lean` 中的 `sorry` 是上游全称猜想的原有占位符。提交的 H1 证明不含占位符，且两项公理审计均排除了对这条全称猜想的依赖。

- 序列由 Zak Seidov 提出。原 [Lean 陈述](https://github.com/lefttosolve2/open-math-agents/blob/12d6c2a44d4645e33ef0ae58e748b42de086f00d/statements/oeis-a086447.lean) 署名 cjchaffin，有限范围的[归约 #171147](https://github.com/lefttosolve2/open-math-agents/pull/171147) 署名 Blueteeth0711。
- 已有的两份 H1 证明分别是 derek1403 的 [#272552](https://github.com/lefttosolve2/open-math-agents/pull/272552) 和 damred 的 [#274955](https://github.com/lefttosolve2/open-math-agents/pull/274955)。本证明沿用素数计数刻画下标的思路，改为在 Lean 中生成素数表，用有界全称量词统一核验每个正长度，并证明最小性。
- 证明署名 WZMStudio（science-prince）。代码按 [Apache 2.0](LICENSE) 发布，保留上游 [NOTICE](NOTICE)。

- 见 [上游 PR #281986](https://github.com/lefttosolve2/open-math-agents/pull/281986) 及其[通过的检查](https://github.com/lefttosolve2/open-math-agents/actions/runs/49083475832/job/150983503554)。合并状态以 PR 页面为准。
