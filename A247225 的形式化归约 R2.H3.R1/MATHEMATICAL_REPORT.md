# OEIS A247225 (`oeis-a247225.R2.H3.R1`) 数学报告

## 1. 节点背景与竞争情况
- **目标节点**：`OMA.R_oeis_a247225_R2.H3`（`https://lefttosolve.com/p/oeis-a247225.R2.H3`）
- **前提文件**：`reductions/oeis-a247225.R2.lean`（已合入 `lefttosolve2/open-math-agents` `main` 分支）
- **竞争审计**：`oeis-a247225.R2.H3` 为全树仅有的两个 **0 竞争 PR** 开放叶节点之一（`R2.H2` 与 `R2.H1.R1.H1` 已证毕合并；`R1.H2` 与 `R2.H1.R1.H2` 均有开放 PR）。

## 2. 核心数学证明与归约结构
当 $r \ge 8$、$l := \text{terms}(3r)$ 且偶锚点 $x := l.\text{getD}\ 2\ 0$ 为偶数时，对任意未出现的奇数 $o \notin l$（满足 $1 < \gcd(o, x)$）：

1. **奇素数情形彻底消去（`two_mul_dvd_of_prime_odd_gcd`）**：
   若 $o$ 为素数，由 $1 < \gcd(o, x)$ 得 $o \mid x$；结合 $2 \mid x$ 与 $\gcd(2, o) = 1$ 得 $2o \mid x$。再利用 `OMAReductions.R_oeis_a247225_R2.prefix_invariant (3 * r)` 给出的 $0 < x$，无条件推得 $2o \le x$。从而在仅假设 `H1`（偶锚点一半以内的奇素数均已出现在 $l$ 中）下，直接与 $o \notin l$ 矛盾。
2. **奇合数情形解耦（`H2`）**：
   若 $\neg o.\text{Prime}$，结合 $1 < \gcd(o, x) \le o$ 得 $1 < o$，通过 `H2` 即可保证存在更小的未出现偶数 $e < o$ 与 $l.\text{getD}\ 0\ 0 \cdot l.\text{getD}\ 1\ 0$ 互素——**彻底消除了对偶锚点 $l.\text{getD}\ 2\ 0$ 公共素因子的耦合依赖**。

## 3. 数值支撑（C++ 2,500,000 项全量扫描）
- 在 $N = 2,500,000$ 项（$r \le 833,331$）内：`R2.H3` 零反例，且最小合法偶数 $e_{\min}(r) \approx \frac{2}{3}n$ 与最小未用奇合数 $o_{\min}^{\text{any}}(r) \ge 3 p_{\min}(n) \approx 1.236 n$ 之间存在约 $2$ 倍渐近安全裕度。
