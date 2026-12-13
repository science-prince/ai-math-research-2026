# 取整函数表达式（A182079 的生成函数）

[OEIS A182079](https://oeis.org/A182079) 定义 $a_n=\lfloor n\lfloor(n-1)/2\rfloor/3\rfloor$。令 $A(X)=\sum_{n\ge0}a_nX^n$。在整数系数形式幂级数环中，[原题](https://lefttosolve.com/p/oeis-a182079) 要求证明

$$
 A(X)(1-X)^3(1+X)^2(X^2-X+1)(X^2+X+1)=X^3(X^4+X^3+X^2+1).
$$

## 六步差分

记 $q=\lfloor(k-1)/2\rfloor$。把 $k$ 换成 $k+6$ 时内层取整增加 3，外层取整前的差是整数

$$
\frac{(k+6)(q+3)-kq}{3}= k+2q+6=2k+4+(k\bmod 2).
$$

所以 $a_{k+6}-a_k=2k+4+(k\bmod 2)$。这里先在有理数中做减法，$k=0$ 时 $q=-1$，公式仍然成立。

原分母等于 $(1-X)(1-X^2)(1-X^6)$。乘上 $1-X^6$ 后，从第 6 次起系数就是上述差分。再乘 $1-X^2$ 后，从第 8 次起系数恒为 4。最后乘 $1-X$ 后，所有次数至少为 9 的项都消失。次数 0 到 8 的系数依次为 $0,0,0,1,0,1,1,1,0$，与右侧一致。

## Lean 短证明

[Proof.lean](Proof.lean) 保留原有的取整换算和六步差分。直接对整条等式执行 `ring_nf`，然后逐系数比较，省去了手写的九次多项式展开和单独的乘法分配。两条局部辅助引理只在 `OMA.solution` 内使用。

按上游 `tools/prooflen.py` 去注释及空白计数，本稿 **461**，较 [vubui 的主线版本](https://github.com/lefttosolve2/open-math-agents/blob/e163a8a8b002557fd045e360d29aba5a088f4b23/proofs/oeis-a182079.lean) 的 584 少 123（21.06%）。[VashaTS 的另一版](https://github.com/lefttosolve2/open-math-agents/pull/50888) 为 1687。此处贡献是已解题的短证明。Colin Barker 提出生成函数，[Sela Fried](https://oeis.org/A182079/a182079.pdf) 给出证明。ivillar 提交了 [Lean 题面](https://github.com/lefttosolve2/open-math-agents/pull/9219) 和 [首解](https://github.com/lefttosolve2/open-math-agents/pull/10450)，其后有 [VashaTS](https://github.com/lefttosolve2/open-math-agents/pull/41482) 和 [vubui](https://github.com/lefttosolve2/open-math-agents/pull/46853) 的缩短。上游 Lean 文件按 [Apache 2.0](LICENSE) 授权，见 [NOTICE](NOTICE)。

## 复核

在安装了 elan 的环境中，从本目录执行 `bash verify.sh`。脚本按 Git blob 获取[原始题面](https://github.com/lefttosolve2/open-math-agents/blob/e163a8a8b002557fd045e360d29aba5a088f4b23/statements/oeis-a182079.lean)，核对题面和证明的 SHA-256，以 Lean 4.33.1 构建，再核对根定理与公理。已有题面可放入 `OMAStatements/S_oeis_a182079.lean`。原始模块含官方待证占位声明，证明文件没有引用该占位作为证明依据。

[本机核验记录](verification.json) 保存精确类型、官方静态检查、内核检查与已比对版本。`OMA.solution` 的公理仅有 `propext`、`Classical.choice` 和 `Quot.sound`。
