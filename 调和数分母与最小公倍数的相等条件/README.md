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

## 平方附近的两项局部估计

设 L = ⌊log₂ X⌋，T = ⌊X/L²⌋。下文的 X、D 和差值均为自然数。配套的 [Band.lean](Band.lean) 单独导入原题面。归约里的 H1、H2 都还没有完整证明。

### H2 在靠近平方的范围内成立

令 X > 2。只要 9D²L ≤ X，满足 p−a ≤ D 的三段相交候选对就至多有 T 对。更强的是，即使把相交要求去掉，对满足 p ≥ X、2 ≤ a < p、p−a ≤ D 且素数 p 整除 H_(a−1) 分子的所有候选对，有 L × 候选对的个数 ≤ 9D²。对角线 a = p 无法满足 a ≤ b < q < p，故不计入 H2。

证明的关键是固定差值 d = p−a。由模 p 的反射对称性，p 必整除 H_d 的分子。记 A_d = lcm(1,…,d) H_d。对 d > 0，切比雪夫函数的显式上界给出 lcm(1,…,d) ≤ 2^(8d)，所以 0 < A_d ≤ 2^(9d)。同一 d 对应的不同 p 的乘积整除 A_d，且每个 p 至少为 2^L。故固定 d 至多有 ⌊9d/L⌋ 对。把 1 到 D 的上界相加即得结论。对应定理为 `gap_fiber`、`strip_bound` 和 `strip_loss`。

### H1 通过部分宽筛后仍有足够多的平方

对任意大的某些 X，取满足 36D²L ≤ X 的任意 D，就有多于 T 个平方候选 a = p，满足 H1 的全部算术条件，并同时排除下面两类宽区间。记 w = q^⌊log_q(p²)⌋，其中 q 为素数、q ≤ p²，令 m = ⌊p²/w⌋。

- p < w ≤ p+D。
- w > p 且 q > 2^(9m)。

先在 X = 2^k 的尺度上找足够多的素数。若从某处起每档素数个数都不超过 C·2^k / k²，则每档素数倒数之和不超过 C/k²，与素数倒数和发散矛盾。取 C = 2。每个奇素数 p 都整除 H_(p−1) 的分子，因而给出筛前的平方候选。

对第一类区间，当 p ≥ 9 时，p < w ≤ 2p 迫使 w = q。否则 q² ≤ 2p，但 p² < wq ≤ 2pq 又迫使 2q > p，矛盾。写 q = p+s，则 s² < p，且 p² = (p−s)q + s²。若此处发生约分，就把 p 映到候选对 (p−s+1,q)。由两坐标之和为 2p+1 可知该映射单射。新差值为 2s−1 ≤ 2D，应用前述计数至多损失 T 个平方。对第二类，直接利用 A_m 的大小界。对应定理为 `rich_bands`、`square_loss` 和 `partial_supply`。

### 两个尚未覆盖的范围

- H1 还须处理 w > p+D 且 q ≤ 2^(9m) 的宽区间。在 X = 32768、D = 7 的样本中，3030 个素数平方通过了近距离筛选，只有 160 个通过完整宽筛。单是底数 3 的最高幂就能排除其中 1137 个。
- H2 还须控制 p−a 更大的候选。比如 a = 879、p = 1213 时，q = 1033、b = 1032、r = 15919、e = 1、c = 67 给出 1066056 < 1066227 < 1066573 < 1067089 < 1082492。这对候选没有通过宽筛，仍须计入 H2。

[bandcheck.py](bandcheck.py) 用标准库的有理数与模逆运算检查 X = 2² 至 2²⁰ 的 19 档，运行后产生 [bands.json](bands.json)。每档用 D1 = ⌊√(X/(36L))⌋、D2 = ⌊√(X/(9L))⌋。最大一档有 73586 个候选平方，D1 = 38 时近筛损失 0，D2 = 76 时有 2 对非对角候选。传入 sweep.py 输出的 rows-65536.json 可交叉核对 X ≤ 32768 的每一对。这里的计数只检验局部估计。

[局部定理的本机回执](band-verdict.json) 记录了 14 个定理的公理清单和源文件 SHA-256。可在与归约相同的 Lean 4.33.1 环境中加载已编译的原题面模块，在 Band.lean 末尾添加以下命令，再执行 `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false Band.lean`。原题面可从上游固定版本的 statements/oeis-a098464.lean 获取，编译时的模块路径为 OMAStatements/S_oeis_a098464.lean。

```lean
#print axioms HarmonicBands.partial_supply
#print axioms HarmonicBands.strip_loss
```

区间判据和反射提示的来源见 [上游题目记录](https://lefttosolve.com/p/oeis-a098464) 中 @perturbedmuffin 和 @wzwzwz9394 的说明。这里将其用于端点按差值分组和素数平方候选的计数。上游 #285460 的官方回执只覆盖原归约文件。新增的 14 个定理由本机 Lean 核验。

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
- 归约文件的本地 Lean 4.33.1 核验无警告，官方 lint、归约 guard 和公理解析器通过。19 个辅助定理与归约主定理仅依赖 propext、Classical.choice、Quot.sound。[本地回执](local-verdict.json) 记录源码哈希、版本与逐项结果。[官方验收文件](official-verdict.json) 记录 [check-proof #285460](https://github.com/lefttosolve2/open-math-agents/actions/runs/49115833809) 对提交 `430612ad23605ded0a5e85fa5818066be8948c65` 给出的 `reduction / accepted`。2026 年 12 月 13 日复核时，归约 PR 仍为 OPEN，尚未合并。
- 复核时在 [上游固定版本](https://github.com/lefttosolve2/open-math-agents/tree/9c5460f73f4824f319c6817a4020b40e1a52a3e4) 配好其指定的 formal-conjectures 环境，将归约文件置于 reductions 目录，执行 `bash tools/check.sh reductions/oeis-a098464.R1.lean`。原题面由 [@unserus](https://github.com/lefttosolve2/open-math-agents/pull/18864) 提供。
- 判据见 [Shiu 定理 2](https://arxiv.org/abs/1607.02863) 和 [Erdős 291(i)](https://www.erdosproblems.com/291)，题目提示中 @perturbedmuffin 也列出了这一判据。文件开头两个引理改写自 [@AlfredMelson](https://github.com/lefttosolve2/open-math-agents/pull/150325) 的 Lean 证明，保留 @Value-DD 和 @jeonbik 的贡献记录。上游代码沿用 [Apache-2.0](LICENSE) 和 [NOTICE](NOTICE)。
