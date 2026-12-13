# 国际象棋马的移动计数

在 $n\times 2n$ 的棋盘上，把马放在所有可能的起点，合计有多少步合法移动？[OEIS A180319](https://oeis.org/A180319) 按有序对计数，从甲到乙和从乙到甲各算一步。

## 从一条轴到整块棋盘

一条长度为 $m$ 的轴上，两个坐标的距离若是 $k>0$，选定较小者就确定了较大者。较小者从 $0$ 取到 $m-k-1$，对调两端点还能得到反方向。因此有 $2\max(m-k,0)$ 个有序对。

马步的两个坐标差的绝对值只能是 $(1,2)$ 或 $(2,1)$。这两类互斥，每类的两个坐标又能独立选择。对 $n\ge2$，

$$
a(n)=4(n-1)(2n-2)+4(n-2)(2n-1)=4(4-9n+4n^2).
$$

例如 $3\times6$ 的棋盘分别贡献 32 和 20 步，合计 52 步。$n=1$ 时没有合法马步。

从 $n=2$ 起，$a(n)$ 是二次多项式，故对 $n\ge5$ 有

$$a(n)-3a(n-1)+3a(n-2)-a(n-3)=0.$$

令 $G(X)=\sum_{n\ge1}a(n)X^n$。乘以 $(1-X)^3$ 后，上式消去五次及以上的系数。零至四次系数依次为 $0,0,8,28,-4$，得到

$$G(X)(1-X)^3=4X^2(2+7X-X^2).$$

## 证明来源与改动

Graziano Aglietti 建立数列，Colin Barker 提出这三个公式。@xor2k 提交了 [Lean 陈述](https://github.com/lefttosolve2/open-math-agents/pull/13967) 和[另一份证明](https://github.com/lefttosolve2/open-math-agents/pull/22920)。Left to Solve 记录的[首个合并证明](https://github.com/lefttosolve2/open-math-agents/pull/37337)来自 @bry789123-star。

本次由 @science-prince 改写为[短证明](proofs/oeis-a180319.lean)，交换求和次序统一正反方向，并在幂级数部分直接复用递推。按官方 `prooflen.py` 规则，[原证明](https://github.com/lefttosolve2/open-math-agents/blob/e38a7ba11e81c59ff3a75cb8cc101a128149c4f7/proofs/oeis-a180319.lean) 计 3053 字符，本稿计 1626 字符，缩短 46.74%。保留 [Apache 2.0 许可](LICENSE)及[上游声明](NOTICE)。提交状态见[Left to Solve](https://lefttosolve.com/p/oeis-a180319)。

## 复现

[本地回执](verification/local-verdict.json) 记录 Lean 4.33.1 的标准工具检查、内核目标比对和传递公理。原导入为 `OMAStatements.S_oeis_a180319`，根声明为 `OMA.solution`。

在已准备好锁定版本 Mathlib 的 Linux 环境中，进入本目录运行 `lake env bash verify.sh`。脚本校验[原陈述](https://github.com/lefttosolve2/open-math-agents/blob/e38a7ba11e81c59ff3a75cb8cc101a128149c4f7/statements/oeis-a180319.lean)的 SHA-256 并按原模块名编译。也可用环境变量 `OMA_STATEMENT` 指定同一文件的本地绝对路径。原题留空部分会产生警告。随后[独立检查](verification/ExactAudit.txt)核对目标类型、显式命题和证明公理，允许的公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。
