# 阿佩里常数的估计

[Lean 证明](proofs/mse-511378.lean) · [平台题面](https://lefttosolve.com/p/mse-511378) · [上游提交](https://github.com/lefttosolve2/open-math-agents/pull/285596) · [本地核验记录](verification/local-verdict.json)

**已通过 Lean 验证。** 设 $\zeta(3)=\sum_{n=1}^\infty 1/n^3$。平台要求证明 $6/5<\zeta(3)<11/9$，并排除所有分母为 1 到 10 的有理表示。这份短证先证明更强的估计

$$
\frac{60544}{50367}<\zeta(3)<\frac{19519}{16238}.
$$

这个区间里，每个分数的正分母都至少为 **66605**，无须预先约分。于是可以一次排除分母 1 到 66604。结论只涉及有限范围。[unemployed 在 Mathematics Stack Exchange 的提问](https://math.stackexchange.com/questions/511378/aperys-constant)涉及更高次整系数多项式，本稿没有解决那个问题。

## 用同一个公式估计余项的两端

先精确算出前 20 项的和 $S$。对 $c>0$，令 $G_c(n)=1/(2n(n+1)+c)$。把相邻两项通分可得

$$
G_c(t-1)-G_c(t)=\frac{4t}{4t^4+4(c-1)t^2+c^2}.
$$

要比较它与 $1/t^3$，只需看分母多出来的 $4(c-1)t^2+c^2$。取 $c=1$，这一项为正，得到下界。再取 $c=1763/1764=1-1/(4\cdot21^2)$。对 $t\ge21$，这一项等于 $c^2-(t/21)^2<0$，得到上界。

从 $t=21$ 开始求和，中间各项依次抵消，末项趋向零。结合前 20 项的和，就有

$$
\frac{60544}{50367}
< S+\frac1{841}
\le \zeta(3)
\le S+\frac1{840+1763/1764}
< \frac{19519}{16238}.
$$

Lean 用 `HasSum` 对同一个可求和序列作移位相减。上式最外侧的两个严格不等式只需有理数运算。

## 为什么分母至少为 66605

设 $a/b$ 落在上述开区间中，$a$ 为整数，$b$ 为正整数。交叉相乘得到两个正整数 $x=50367a-60544b$ 与 $y=19519b-16238a$。利用 $50367\cdot19519-16238\cdot60544=1$ 消去 $a$，便有

$$
b=16238x+50367y\ge16238+50367=66605.
$$

两端分数的分子、分母分别相加，得到区间内的 $80063/66605$。这说明只靠该开区间就能得到的分母下界恰好是 66605。这个分数只是区间内的例子。

## 同题证明的长度

[@Genbox 提交的正式题面](https://github.com/lefttosolve2/open-math-agents/pull/90606)限定了要验证的命题。本稿沿用原题导入和声明，改用双边余项估计和一次整数消元。按上游 [prooflen.py](https://github.com/lefttosolve2/open-math-agents/blob/bb1fdc74075a78a9928903b15f9802b2c085048d/tools/prooflen.py) 去掉空白和注释后计长。以下对照来自 2026 年 12 月 13 日核对的 PR 版本，[全部 12 份对照](verification/lengths.json)保留了提交和文件哈希。

| 作者和稿件 | 计数字符 | 本稿缩短 |
|---|---:|---:|
| [@zarnab222-dev #91642](https://github.com/lefttosolve2/open-math-agents/pull/91642) 和 [@1-13rm0d #266156](https://github.com/lefttosolve2/open-math-agents/pull/266156) | 1807 | 16.93% |
| [@Oceanswave #119152](https://github.com/lefttosolve2/open-math-agents/pull/119152) | 1753 | 14.38% |
| [@faddat #206621](https://github.com/lefttosolve2/open-math-agents/pull/206621) 和 [#222346](https://github.com/lefttosolve2/open-math-agents/pull/222346) | 1644 | 8.70% |
| @science-prince（WZMStudio） | 1501 | — |

## 复现与核验

在装有 Elan、Git 与 GNU coreutils 的 Linux 环境进入本目录，运行

```bash
lake exe cache get
lake env bash verify.sh
```

[随附的原始题面](verification/upstream/mse-511378.lean.txt)与[上游固定版本](https://github.com/lefttosolve2/open-math-agents/blob/bb1fdc74075a78a9928903b15f9802b2c085048d/statements/mse-511378.lean) 逐字节一致。依赖就绪后，脚本直接读取该文本副本，核对 SHA-256 并在临时目录中构建原题模块，无须再次下载题面。运行 `bash verify.sh --prepare` 可单独核对文件哈希和组装后的检查文件。依赖锁定为 Lean 4.33.1 及对应的 Mathlib。

证明仅导入 `OMAStatements.S_mse_511378`。`OMA.apery` 给出更强的估计，`OMA.solution` 逐项推出原目标。脚本在原导入之后插入[上游 guard](verification/oma_guard.lean)，再检查根命名空间的类型和两个定理的公理。题面自身保留待证占位，两条定理的公理只有 `propext`、`Classical.choice`、`Quot.sound`。本地核验、个人仓 CI、上游验收与合并各有独立记录。

Lean 代码采用 [Apache-2.0](LICENSE)，保留[上游署名与许可](NOTICE)。原帖的作者与许可见所引页面。
