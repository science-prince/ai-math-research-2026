# 二次表达式的取整（A184674 与 A014616）

对每个整数 $n\ge 2$，有

$$
n+\left\lfloor\left(\frac n2-\frac{1}{2n}\right)^2\right\rfloor
=\left\lfloor\frac{(n-1)^2+6(n-1)+1}{4}\right\rfloor.
$$

[本稿](oeis-a184674.lean) 缩短了 [Left to Solve 的已有证明](https://lefttosolve.com/p/oeis-a184674)。按同一版本的 `tools/prooflen.py` 去掉注释和空白后，从 **796** 个字符降至 **448** 个，减少 **348** 个（**43.72%**）。

## 两边为何相等

把左边的整数 $n$ 移进取整符号。设左右取整符号里的量分别为 $x,y$，则

$$
y=n+\frac{n^2}4-1,\qquad x=y+\frac12+\frac{1}{4n^2}.
$$

令 $m=\lfloor y\rfloor$。平方数除以 4 的余数只有 0 和 1。

| $n$ | $m$ | $y-m$ | $x-m$ |
|---|---|---|---|
| $2k$ | $k^2+2k-1$ | $0$ | $1/2+1/(4n^2)$ |
| $2k+1$ | $k^2+3k$ | $1/4$ | $3/4+1/(4n^2)$ |

由于 $n\ge 2$，有 $0<1/(4n^2)\le 1/16$。表中最后两列均落在 $[0,1)$ 内，所以两个取整值都是 $m$。这个范围也保证了右边的下标 $n-1$ 至少为 1。

Lean 直接选取表中的整数，利用 `Int.floor_eq_iff` 将两个取整等式化为上下界，再消去分母并用多项式运算证明。这样省去了主线证明中先求四倍表达式的取整、再做整数除法的步骤。

## 精确核验

- [原题模块](https://github.com/lefttosolve2/open-math-agents/blob/61c033da5aab8172008da1f0704107e7d1f86e59/statements/oeis-a184674.lean) 的域为自然数，在有理数上计算，以整数表示取整值。
- 保留 `import OMAStatements.S_oeis_a184674` 和 `theorem OMA.solution : type_of% @OMA.S_oeis_a184674.main`。没有引用原题占位证明。
- [本地核验记录](verification.json) 对应 Lean 4.33.1 和 [formal-conjectures 的固定版本](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)。官方的声明检查器确认目标一致。依赖公理仅有 `propext`、`Classical.choice`、`Quot.sound`。上游的审查与合并状态以 GitHub 为准。

在已配置上述版本的 [上游仓库](https://github.com/lefttosolve2/open-math-agents/tree/61c033da5aab8172008da1f0704107e7d1f86e59) 独立检出中复核时，先保留 [原证明](https://github.com/lefttosolve2/open-math-agents/blob/61c033da5aab8172008da1f0704107e7d1f86e59/proofs/oeis-a184674.lean)，再将本稿放入 `proofs/oeis-a184674.lean`。用 `tools/prooflen.py` 依次传入原证明和本稿比较长度，再执行 `tools/oma.sh check oeis-a184674`。仓库自带的题面占位符只用于指定目标。

## 来源与署名

R. J. Mathar 在 [OEIS A184674](https://oeis.org/A184674) 提出与 [A014616](https://oeis.org/A014616) 的关系，Stefano Spezia 于 2023 年确认。OEIS 元数据遵循 CC BY-SA 4.0。

上游题面署名 Heart-galaxy。平台记录的首个合并解答为 [Raimo33 的 #9428](https://github.com/lefttosolve2/open-math-agents/pull/9428)，当前主线文件还保留了 hubertgabrys 的原证明署名。[jacksundaynature 的 #132412](https://github.com/lefttosolve2/open-math-agents/pull/132412) 已使用奇偶分类与单独的误差界引理。比较基线为 [erenbati 的 #169607](https://github.com/lefttosolve2/open-math-agents/pull/169607)。本稿由 WZMStudio（science-prince）使用 Codex 完成，贡献为缩短证明。Lean 文件按 [Apache-2.0](LICENSE) 发布，见 [NOTICE](NOTICE)。
