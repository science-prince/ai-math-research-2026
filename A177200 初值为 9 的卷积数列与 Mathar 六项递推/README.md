# A177200 初值为 9 的卷积数列与 Mathar 六项递推

[Lean 证明](proofs/oeis-a177200.lean)对所有整数下标 $n\ge 5$ 证明了 R. J. Mathar 的六项递推。按 [Left to Solve](https://lefttosolve.com/p/oeis-a177200) 的计数方式，证明由主线的 835 字符缩至 **703 字符**，减少 15.81%。本地核验结果见[记录](verification/local.json)和[公理报告](verification/lean.log)。

## 定义与目标

Richard Choulet 的数列从 $a_0=1$、$a_1=9$ 开始。对 $n\ge1$，令

$$
a_{n+1}=\sum_{i=0}^{n}a_i a_{n-i}-n.
$$

它的前七项是 $1,9,17,113,529,3377,20113$。目标为

$$
\begin{aligned}
0={}&(n+1)a_n+(2-7n)a_{n-1}+(43-17n)a_{n-2}\\
&+3(29n-90)a_{n-3}+96(4-n)a_{n-4}+32(n-5)a_{n-5}.
\end{aligned}
$$

## 直接取卷积余项的二阶差分

在整数形式幂级数环中取 $A=\sum_{n\ge0}a_n X^n$，定义 $F=1+8X+XA^2-A$。常数项为 $1-a_0=0$，一次项为 $8+a_0^2-a_1=0$。其余各项由卷积递推给出 $[X^{n+1}]F=n$。因此 $F$ 的系数依次为 $0,0,1,2,3,\ldots$，二阶差分只在二次项上等于 1。一次系数比较就得到

$$
F-2XF+X^2F=X^2.
$$

令 $B=(1-X)(1-2XA)$。把上式乘以 $4X$ 并配方，得到

$$
B^2=(1-X)^2(1-4X-32X^2)+4X^3=1-6X-23X^2+64X^3-32X^4=:G.
$$

形式求导后乘以 $B$，便有 $2GB'=G'B$。记 $g_j=[X^j]G$。当 $n\ge5$ 时，$0\le j\le4$ 保证 $n+1-j\ge2$，故 $[X^{n+1-j}]B=-2(a_{n-j}-a_{n-j-1})$。比较 $X^n$ 的系数得

$$
\sum_{j=0}^{4}(2n+2-3j)g_j(a_{n-j}-a_{n-j-1})=0.
$$

将相邻项合并并约去 2，即得目标。Lean 中 $n=5$ 交由内核直接计算，其余情况写成 $n=m+6$ 后统一取系数。

## 来源与改进

- [OEIS A177200](https://oeis.org/A177200) 记录了 Choulet 的数列及 Mathar 的公式。题面文字按 CC BY-SA 4.0 署名。
- @jleguina 提交了[原声明 #13786](https://github.com/lefttosolve2/open-math-agents/pull/13786)和[首证 #22251](https://github.com/lefttosolve2/open-math-agents/pull/22251)。此后有 [@baejh3333-del](https://github.com/lefttosolve2/open-math-agents/pull/30241)、[@VashaTS](https://github.com/lefttosolve2/open-math-agents/pull/50667)、[@colorcatalyst](https://github.com/lefttosolve2/open-math-agents/pull/61003) 和 [@bepolabs](https://github.com/lefttosolve2/open-math-agents/pull/117444) 的改进。
- 本稿沿用[主线证明](https://github.com/lefttosolve2/open-math-agents/blob/e163a8a8b002557fd045e360d29aba5a088f4b23/proofs/oeis-a177200.lean)的配方与微分法。[@qitanda 的批量稿 #269797](https://github.com/lefttosolve2/open-math-agents/blob/1d2fbad7dbdd61d12df9d45434b2badd1f2e06fc/proofs/oeis-a177200.lean)合并了两次系数检查，计 783 字符。受[初值为 7 的相关证明](https://github.com/lefttosolve2/open-math-agents/pull/281969)启发，本稿直接处理余项，去掉辅助级数及其递推，再减少 80 字符。代码许可见 [LICENSE](LICENSE) 和 [NOTICE](NOTICE)。

## 复核

固定 Lean 4.33.1 和随附清单中的 Mathlib 版本。在有对应依赖及缓存的独立环境中，从本目录运行 `bash scripts/verify.sh`。脚本先核对散列，再从[原始题面](upstream/statement.lean.txt)编译模块，插入[上游守卫](upstream/oma_guard.lean.txt)检查根定理 `OMA.solution` 的类型，并打印公理。题面保留平台占位符，证明只引用题目的类型。证明通过内核检查，公理仅有 `propext`、`Classical.choice` 和 `Quot.sound`。
