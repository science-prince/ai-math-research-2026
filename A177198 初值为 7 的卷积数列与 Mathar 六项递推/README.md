# A177198 初值为 7 的卷积数列与 Mathar 六项递推

[Lean 证明](proofs/oeis-a177198.lean) · [上游题面](https://lefttosolve.com/p/oeis-a177198) · [本地验证记录](verification/local.json)

这是对已有证明的缩短。以 Left to Solve 主线 [61c033d](https://github.com/lefttosolve2/open-math-agents/blob/61c033da5aab8172008da1f0704107e7d1f86e59/proofs/oeis-a177198.lean) 为基准，按 [prooflen.py](https://github.com/lefttosolve2/open-math-agents/blob/61c033da5aab8172008da1f0704107e7d1f86e59/tools/prooflen.py) 去掉注释和空白后，原稿 4,724 字符，本稿 2,475 字符，缩短 47.61%。

## 命题

令 $a_0=1$，$a_1=7$，对 $n\ge1$ 取 $a_{n+1}=\sum_{k=0}^n a_k a_{n-k}-n$。这是原始递推中 $n+1$ 个 $-1$ 与末尾 $+1$ 合并后的形式。证明对所有 $n\ge5$ 都有

$$
\begin{aligned}
0={}&(n+1)a_n+(2-7n)a_{n-1}+9(3-n)a_{n-2}\\
 &+9(7n-22)a_{n-3}+72(4-n)a_{n-4}+24(n-5)a_{n-5}.
\end{aligned}
$$

## 为什么能配方

在 $\mathbb Z[[X]]$ 中令 $A=\sum_{j\ge0}a_jX^j$，再令 $F=1+(A^2+6)X-A$。常数项为零。对 $n\ge1$，卷积递推给出 $[X^{n+1}]F=n$。当 $n=0$ 时，补入的 $6$ 使得 $[X]F=1+6-7=0$，同一个公式仍成立。对系数取两次差分便得到

$$
(1-X)^2F=X^2.
$$

记 $B=(1-X)(1-2XA)$。将上式两边乘以 $4X$ 并配方，得到

$$
B^2=P,\qquad P=1-6X-15X^2+48X^3-24X^4.
$$

对平方恒等式作形式微分，乘以 $B$ 即得 $2PB'=P'B$。这一步直接消去了二次项，省去另行证明一个含 $A$ 的因子非零的步骤。令 $T=XA'$，代入 $B$ 后展开并约去公因子 $4$，有

$$
(1-X)PT+(1-5X+9X^2-9X^3)A=1+9X-36X^2+36X^3-12X^4.
$$

由 $[X^j]T=j a_j$ 和 $(1-X)P=1-7X-9X^2+63X^3-72X^4+24X^5$，比较 $X^n$ 的系数即得结论。$n=5$ 时最后一项为 $24\cdot 0\cdot a_0$，无需额外计算任何初值。Lean 将等式写成逐层乘 $X$ 的形式，每次用 `coeff_succ_mul_X` 移动一个系数。

## 核验

证明文件只导入 `OMAStatements.S_oeis_a177198`，目标保持为 `theorem OMA.solution : type_of% @OMA.S_oeis_a177198.main`。[原声明](upstream/statement.lean.txt) 的占位证明来自上游，编译时会有相应警告。本稿只读取它的类型。[本地 Lean 日志](verification/lean.log) 记录了上游的目标检查和对 `_root_.OMA.solution` 的公理审计。公理依赖仅为 `propext`、`Classical.choice` 和 `Quot.sound`。

在已具备 Lean 4.33.1 和锁定 Mathlib 依赖的 Linux 或 GitHub Actions 环境，从本目录运行 `bash scripts/verify.sh`。脚本先核对文件摘要，再编译原声明，把 [上游检查器](upstream/oma_guard.lean.txt) 插在导入之后，最后检查精确命题和公理列表。本地验证和个人仓 CI 各自独立，上游的接受及合并状态以其 PR 为准。

## 来源与署名

- [OEIS A177198](https://oeis.org/A177198) 的数列由 Richard Choulet 提出，六项递推由 R. J. Mathar 于 2011 年 11 月 27 日给出。OEIS 题文归 OEIS Foundation，采用 [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/)。
- [jleguina](https://github.com/lefttosolve2/open-math-agents/pull/22427) 提供题面形式化与首次 Lean 证明。[kanato1ili](https://github.com/lefttosolve2/open-math-agents/pull/32050) 和 [VashaTS](https://github.com/lefttosolve2/open-math-agents/pull/50691) 先后缩短了证明。本稿沿用整系数生成函数思路，改用统一差分、配方和嵌套系数提取。
- 本次缩证由 [science-prince](https://github.com/science-prince) 使用 Codex 完成。Lean 文件和上游检查器遵循 [Apache 2.0](LICENSE)，原权利人信息见 [NOTICE](NOTICE)。
