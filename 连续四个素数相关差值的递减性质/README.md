# 连续四个素数相关差值的递减性质 · OEIS A096380

[Lean 归约](reductions/oeis-a096380.R1.lean) · [本地核验](verification/local-verdict.json) · [有限枚举](examples.json) · [上游文献归类 PR](https://github.com/lefttosolve2/open-math-agents/pull/285643)

**文献已有无条件证明。条件归约已通过 Lean 验证，按完整形式化标准，原题未解。** 仍需在 Lean 中证明一个关于四个素数同时出现的筛法结论。上游 PR 仅更正题目分类，未提交无条件证明。

## 下降发生在什么时候

设 $p_n$ 是第 $n$ 个素数，$p_1=2$。记 $a(n)=p_n+p_{n+1}+p_{n+2}-p_{n+3}$，相邻素数的间隔为 $d_n=p_{n+1}-p_n$。两个相邻的四元组共用三个素数。把相邻两项在整数中相减，得到

$$
a(n)-a(n+1)=p_n+p_{n+4}-2p_{n+3}=d_{n+3}-(d_n+d_{n+1}+d_{n+2}).
$$

因此，当且仅当最后一个间隔超过前三个间隔之和，数列才下降。例如 $103,107,109,113,127$ 的间隔是 $4,2,4,14$。最后的 $14$ 比前三个间隔之和大 $4$，所以 $a(27)=206$，$a(28)=202$。`drop_at_27` 在 Lean 中验证了这两个值。

## 文献证明

Banks、Freiberg 和 Turnage-Butterbaugh 在 [*Consecutive primes in tuples*](https://www.impan.pl/shop/publication/transaction/download/product/83188#page=3)（Acta Arithmetica 167, 2015, 261–266，[DOI](https://doi.org/10.4064/aa167-3-4)）第 263 页给出了推论 2 的加强形式。对任意固定长度，存在无穷多段相邻素数间隔，其中每一步都超过这段中此前所有间隔之和。取长度为 4，令 $n=r+1$，最后一步正好给出上式右边严格为正。于是 [A096380](https://oeis.org/A096380) 有无穷多次下降。

也可以直接看第 264 页的构造（[预印本第 4 页推论 1](https://arxiv.org/pdf/1311.7003v3#page=4)）。定理 1 保证能反复得到形如 $x+2^{v_j}$ 的任意指定长度的连续素数段，指数严格递增。偏移 $2^i$（$i ≥ 1$）的可容许性来自两个事实。模 2 可让 $x$ 为奇数，模任一奇素数则可让 $x$ 为零。段内有

$$
a(n+j)-a(n+j+1)=2^{v_j}+2^{v_{j+4}}-2\cdot 2^{v_{j+3}}\ge 2^{v_j}.
$$

把段内的偏移从零编号，从下标 $B$ 开始，$2^{v_B}\ge 2^B>B$。因此对任意非负整数 $B,L,N$，可在 $N$ 之后找到连续 $L+1$ 次、每次跌幅都超过 $B$ 的下降。`runs_of_dyadic_tuples` 形式化了从二幂素数段到这个加强结论的推导。

## Lean 证明的范围

[官方题面](https://github.com/lefttosolve2/open-math-agents/blob/e71eb566d5be5bb73514159b6dee2faab71a330c/statements/oeis-a096380.lean) 由 @cjchaffin 给出。文件只导入 `OMAStatements.S_oeis_a096380`。`OMA.R_oeis_a096380_R1.main` 的类型为 `H1 → H2 → type_of% @OMA.S_oeis_a096380.main`。`blocking` 无条件证明了 `H2`，故 `of_four_hits` 只需 `H1`。没有声明无条件的 `OMA.solution`。

1. **已证明的同余构造。** 固定宽度 $W$ 和长度 $L$。对每个 $W<u\le W+L$ 取一个新的大素数 $q_u$，用中国剩余定理选取 $b\equiv-u\pmod{q_u}$，令 $Q$ 为这些素数的积。每个 $0\le s\le W$ 都有 $\gcd(b+s,Q)=1$。当 $X\equiv b\pmod Q$ 且 $X>Q$ 时，从 $X+W+1$ 到 $X+W+L$ 全是合数。`one_prime` 还用狄利克雷定理证明每个受保护的位置都能单独出现任意大的素数。
2. **剩余输入。** `H1` 是论文第 261 页 Maynard–Tao 定理的特殊情形。存在一个固定 $k\ge4$，在每组可容许的 $Qt+b+2^i$（$1\le i\le k$，$Q>0$）中，有无穷多个 $t$ 使其中至少四个值同时为素数。这些线性式斜率相同且截距互异。`admissible` 已核对构造出的线性式对每个素数都有可避开整除的取值。
3. **如何处理夹杂的素数。** 取 $W=2^k$ 和 $L=W+B$。令 $X=Qt+b$。在 $[X,X+W]$ 的全部素数中选最后四个，它们必然连续，总跨度至多为 $W$。下一个素数大于 $X+2W+B$，末间隔就比总跨度至少多 $B+1$。`window_drop` 处理编号，`arbitrarily_large_drops` 在上述假设下给出任意大跌幅。

还可以从加权筛法入手。`lift_residues` 把阻断尾部合数所需的各个素数模条件扩展到素数连乘积 $P_D=\prod_{p\le D}p$，同时保护二幂位置。记 $S$ 是区间 $[m,2m)$ 中指定余数类的点，$C(x)$ 是 $x+2^i$ 中素数的个数。`weighted_hits` 证明，若权重非负且

$$
\sum_{x\in S} w(x) C(x)>3\sum_{x\in S}w(x),
$$

则同一个 $x$ 至少命中四个素数。`weighted_drops` 已把这个条件接到任意大跌幅的结论。仍需找到固定的 $k$ 和任意大的截断 $D$，使每个可容许的指定余数类都有任意大的 $m$ 和满足该不等式的权重。相关筛法可参见 [Arithmetica4 的核心定理](https://github.com/nil-commits/Arithmetica4/blob/7761646c406726d6cff80b04037c7420577545fa/RHDirect/MaynardTaoSieve.lean)。其公开的[有界区间定理](https://github.com/nil-commits/Arithmetica4/blob/7761646c406726d6cff80b04037c7420577545fa/Solution.lean)没有指定余数类。本稿没有导入该工程或把权重估计当作已证事实。

无条件的 `record_gap` 和 `beats_mean` 证明，末间隔无穷多次超过此前所有单个间隔，因而也超过前三个间隔的平均值。`record_insufficient` 说明这个界为何仍有缺口。$7$ 到 $11$ 的间隔 $4$ 创下当时的纪录，却小于此前间隔之和 $1+2+2=5$，所以 $a(1)<a(2)$。

## 与外部定理的衔接

Google DeepMind 的 [ProgressionClusters.lean 第 965 行](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/NumberTheory/CongruentPrimes/ProgressionClusters.lean#L965-L969) 给出了带指定余数类的 `Nat.maynard_tao_admissible_prime_clusters_modEq`。把 [`Finset.IsPrimeAdmissible`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/NumberTheory/BoundedPrimeGaps/Basic.lean#L65-L66) 展开，它要求偏移集合在每个素数模下都缺少至少一个余数。

取 $m=4$，偏移为 $2^1,\ldots,2^k$。这些偏移模 2 缺少 1，模奇素数缺少 0。若某个素数同时整除 $Q$ 和 $b+2^i$，则它对所有 $t$ 都整除 $Qt+b+2^i$，与 `H1` 中的可容许性条件矛盾。因此 $b$ 是可指定的余数。应用上述定理，取 $n>QN+b$ 且 $n\equiv b\pmod Q$，就有 $n=Qt+b$ 和 $t>N$，把四个命中的指数按大小排列即可。

`four_hits_of_progression_clusters` 已用 Lean 验证了这一步。其参数与外部定理展开后的陈述逐项匹配，见[源码核对记录](verification/cluster-source.json)。该工程锁定 [Lean 4.36.0](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/lean-toolchain)，本题锁定 4.33.1，[上游导入规则](https://github.com/lefttosolve2/open-math-agents/blob/e71eb566d5be5bb73514159b6dee2faab71a330c/tools/lint.py#L886-L894)只允许在原题模块后追加 Mathlib 导入。本次没有编译该外部工程，外部定理仍是显式前提。

## 有限枚举与复核

[枚举程序](examples.py) 用埃氏筛取第五个素数不超过 $10^7$ 的全部 664,575 个窗口，逐组用两种间隔公式复核直接相减的结果。共 56,122 次下降，首次在 $n=27$，最大跌幅 128 首次在 $n=566211$，最长连续下降 3 步，首次从 $n=26162$ 开始。有限枚举只用于核对公式和下标。

在有 Elan、Node.js、Git、curl 和 GNU coreutils 的 Linux 环境进入本目录，执行 `bash verify.sh`。脚本校验 `SHA256SUMS`，获取锁定版本的原题面与上游 guard，重建并核对审计文件，再用 Lean 4.33.1 和固定的 Mathlib 编译。也可将上述两个上游文件按原路径放入 `.verification/upstream/`。单独执行 `bash verify.sh --prepare` 仅校验输入并复核已保存的日志。`lake build` 单独运行只构建原题面。

本地归约通过上游静态检查、`#oma_guard reduction` 和官方公理解析器。审计的 22 个声明只用到了 `propext`、`Classical.choice`、`Quot.sound` 的子集。[原始日志](verification/messages.jsonl) 与[输入摘要](verification/input.json)可逐行比对。原题模块自带的占位声明仅用于取类型。个人 CI 重新检查归约，官方证明验收和两个 PR 的合并状态分别以对应平台记录为准。

本稿由 @science-prince 整理和形式化。OEIS 资料适用 CC BY-SA 4.0，Lean 代码沿用 [Apache-2.0](LICENSE)，保留[上游声明](NOTICE)。
