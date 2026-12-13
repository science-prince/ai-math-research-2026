# 取整函数交错和 · OEIS A075997

[Lean 证明](Proof.lean) · [核验记录](verification.json) · [Left to Solve 题面](https://lefttosolve.com/p/oeis-a075997)

本稿给出 [@xor2k 首解](https://github.com/lefttosolve2/open-math-agents/pull/7010) 的短证明。直接对格点换序，可以省去两个端点的修正。用整除判定进位，还能把分奇偶计算余数的两段证明合为一步。

## 恒等式

对整数 $x,y$，令 $d=|x-y|$。若 $(x+y)\bmod d$ 与 $(x\bmod d)+(y\bmod d)$ 不同，记 $f(x,y)=1$，否则记为 $0$。对每个自然数 $n$，有

$$
\sum_{k=2}^n (-1)^k \left\lfloor\frac nk\right\rfloor
= \sum_{j=1}^{n-1} f(n+j,n-j).
$$

## 两边为何相等

左边的第 $k$ 项可以看作满足 $j\ge1$ 且 $jk\le n$ 的每个格点各贡献 $(-1)^k$。由于 $k\ge2$，这些点都满足 $j\le n-1$。先固定 $j$，设 $q=\lfloor n/j\rfloor$。内层和从 $k=2$ 到 $q$，相邻的正负项两两抵消。若 $q$ 为偶数，最后剩下 $1$，若 $q$ 为奇数，和为 $0$。当 $q=1$ 时，内层和为空，也符合这一结论。

右边取 $x=n+j$、$y=n-j$，则 $d=2j$。两数模 $2j$ 的余数相同，记为 $s$。令 $r=n\bmod j$，则 $(x+y)\bmod (2j)=2r$。所以不进位恰好等价于 $s=r$。因为 $0\le r<j$ 且 $j>0$，这又等价于

$$
2j\mid (n+j)-r = j(q+1) \quad\Longleftrightarrow\quad 2\mid(q+1).
$$

故进位恰好发生在 $q$ 为偶数时，两边逐项相同。$n=0,1$ 时两个和都为空。

## 同一目标的计长对照

按上游 [计长器](https://github.com/lefttosolve2/open-math-agents/blob/61c033da5aab8172008da1f0704107e7d1f86e59/tools/prooflen.py) 去掉注释与空白后计算。表中使用固定的源文件版本，审查和合并状态以上游实时记录为准。

| 证明 | 字符数 | 本稿缩短 |
|---|---:|---:|
| [主线 @xor2k](https://github.com/lefttosolve2/open-math-agents/blob/61c033da5aab8172008da1f0704107e7d1f86e59/proofs/oeis-a075997.lean) | 3087 | 49.40% |
| [PR #248143 中 @scsa007316 的版本](https://github.com/lefttosolve2/open-math-agents/pull/248143) | 2913 | 46.38% |
| 本稿 @science-prince | 1562 | — |

## 复现

在装有 Elan、Git、curl 和 GNU coreutils 的 Linux 环境进入本目录，运行 `bash verify.sh`。脚本按固定提交获取[官方题面](https://github.com/lefttosolve2/open-math-agents/blob/61c033da5aab8172008da1f0704107e7d1f86e59/statements/oeis-a075997.lean)，核对题面及证明的 SHA-256，使用 Lean 4.33.1 与锁定的 Mathlib 构建证明，随后以 [Check.lean](Check.lean) 复查根声明类型及公理。也可以先将同版题面放到 `OMAStatements/S_oeis_a075997.lean`。

原题模块中的待证声明仅提供类型。证明文件只导入 `OMAStatements.S_oeis_a075997`，根定理为 `theorem OMA.solution : type_of% @OMA.S_oeis_a075997.main`。本地核验还插入上游 `oma_guard.lean`，由内核比对导入的原声明和本稿，公理报告只有 `propext`、`Classical.choice`、`Quot.sound`。

[OEIS A075997](https://oeis.org/A075997) 记录了 Leroy Quet 于 2006 年提出的偶商计数解释和 Benedict W. J. Irwin 于 2016 年提出的进位恒等式。OEIS 资料适用 CC BY-SA 4.0。Lean 代码沿用 [Apache-2.0](LICENSE)，保留[上游署名与许可说明](NOTICE)。
