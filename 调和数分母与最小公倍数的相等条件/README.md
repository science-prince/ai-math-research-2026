# 调和数分母与最小公倍数的相等条件

**原题未解。条件归约已通过 Lean 验证。** 题目问有无无穷多个正整数 k 使第 k 个调和数的最简分母等于从 1 到 k 的最小公倍数。证明无穷性还缺下面的 H1 和 H2。

[OEIS A098464](https://oeis.org/A098464) · [Left to Solve 题面](https://lefttosolve.com/p/oeis-a098464) · [归约 PR #285460](https://github.com/lefttosolve2/open-math-agents/pull/285460)

## 为什么看右端点

素数 r 若整除调和数 H_d 的分子，其中 1 ≤ d < r，那么对每个正整数 e，区间 [d r^e, (d+1) r^e) 都会发生约分。所有这样的区间恰好覆盖不合格的正整数。每一段连续合格数，除了从 1 开始的第一段，都必须从某个区间的右端点开始。这个端点对应的素数唯一。

考察 n = ap，其中 p 是素数，2 ≤ a ≤ p ≤ 2a，且 p 整除 H_(a−1) 的分子。先剔除被宽度大于 p 的区间覆盖的 n。此时仍能覆盖 n 的区间，宽度只能是满足 √n < q < p 的素数 q。因此平方端点通过这一步就已经合格。

对于其余端点，选取覆盖 n 的区间中右端点最远的一个，记为 y。若 y 仍不合格，覆盖 y 的区间必须在 n 和 y 之间才开始。否则它在 n 处已经存在，而其右端点比 y 更远。由此得到无条件引理 `start_or_chain`，每个通过宽区间筛选的端点，要么在 [n,n+p) 中找到合格段的起点，要么存在以下三段依次相交的关系，其中第二、三段的调和数下标都小于 q。

    bq < ap < c r^e < (b+1)q < (c+1)r^e

比如 161 × 199 = 32039 仍受素数 179 影响。到达 179² = 32041 就进入合格段。不同端点可能落入同一段，证明只要求能找到足够大的起点，不把这些转移直接相加。

## 两项未证估计

对 X ≤ p < 2X，令 T = ⌊X / ⌊log₂ X⌋²⌋。

- H1 要求在任意大的某些尺度 X 上，通过宽区间筛选的候选对 (a,p) 多于 T。
- H2 要求在所有充分大的尺度 X 上，筛选前能形成上述三段相交的候选对至多 T。每对只计一次。文件中的 `chain_bound_of_first_moment` 证明，控制全部窄穿越次数的旧估计足以推出 H2。

两项同时成立，就有任意大的候选通过宽区间筛选且没有这种三段相交，进而有任意大的合格段起点。

## 数值复核

| X | 候选对 | 通过宽筛 | 全部窄穿越次数 | 有三段相交的候选对 | T |
|---:|---:|---:|---:|---:|---:|
| 2048 | 392 | 13 | 7 | 0 | 16 |
| 4096 | 674 | 88 | 17 | 0 | 28 |
| 8192 | 1296 | 158 | 32 | 2 | 48 |
| 16384 | 2370 | 187 | 60 | 4 | 83 |
| 32768 | 4564 | 246 | 89 | 2 | 145 |

在完整的 p < 65536 范围内，共 9746 个候选对，218 次窄穿越，9 对满足三段相交条件。X = 2048 时通过宽筛的 13 对少于阈值 16。有限计算不能证明 H1 或 H2。

在空目录中用含 NumPy 和 Numba 的 Python 环境运行 `sweep.py 65536`，参数为区间上界的平方根。复核环境为 Python 3.12.12、NumPy 2.5.0、Numba 0.67.0。脚本使用模素数的阶乘递推生成区间，再用有理数和最小公倍数直接核对前 10000 个整数。正整数至 2³² 共有 266950356 项，分成 1476 段。脚本在工作目录输出汇总、候选明细和区间列表。可与 [汇总](sweep-65536.json) 对照。汇总中的 recovered 还包括 p ≥ 65536 且 ap+p ≤ 2³² 的端点。

## Lean 核验与来源

- [归约文件](oeis-a098464.R1.lean) 仅导入 `OMAStatements.S_oeis_a098464`，精确声明为 `OMA.R_oeis_a098464_R1.main : H1 → H2 → type_of% @OMA.S_oeis_a098464.main`。
- 本地 Lean 4.33.1 核验无警告，官方 lint、归约 guard 和公理解析器通过。19 个辅助定理与归约主定理仅依赖 propext、Classical.choice、Quot.sound。[本地回执](local-verdict.json) 记录源码哈希、版本与逐项结果。[官方验收文件](official-verdict.json) 记录 [check-proof #285460](https://github.com/lefttosolve2/open-math-agents/actions/runs/49115833809) 对提交 `430612ad23605ded0a5e85fa5818066be8948c65` 给出的 `reduction / accepted`。2026 年 12 月 13 日复核时，归约 PR 仍为 OPEN，尚未合并。
- 复核时在 [上游固定版本](https://github.com/lefttosolve2/open-math-agents/tree/9c5460f73f4824f319c6817a4020b40e1a52a3e4) 配好其指定的 formal-conjectures 环境，将归约文件置于 reductions 目录，执行 `bash tools/check.sh reductions/oeis-a098464.R1.lean`。原题面由 [@unserus](https://github.com/lefttosolve2/open-math-agents/pull/18864) 提供。
- 判据见 [Shiu 定理 2](https://arxiv.org/abs/1607.02863) 和 [Erdős 291(i)](https://www.erdosproblems.com/291)，题目提示中 @perturbedmuffin 也列出了这一判据。文件开头两个引理改写自 [@AlfredMelson](https://github.com/lefttosolve2/open-math-agents/pull/150325) 的 Lean 证明，保留 @Value-DD 和 @jeonbik 的贡献记录。上游代码沿用 [Apache-2.0](LICENSE) 和 [NOTICE](NOTICE)。
