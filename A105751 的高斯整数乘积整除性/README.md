# A105751：每个素数都整除一个非零的高斯乘积虚部

## 原题与之前的证明

[OEIS A105751](https://oeis.org/A105751) 取 $\prod_{k=0}^{n}(1+ki)$ 的虚部作为数列项。[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/105751.lean) 把复数乘积的虚部取整，目标 [`OeisA105751.prime_divides_some_term`](https://lefttosolve.com/p/OeisA105751.prime_divides_some_term) 是：给定自然数素数 $p$，存在 $n$ 使得 $a(n)\ne0$ 且 $p\mid a(n)$（在整数中）。

首个 Lean 证明见 [eitanteperman（#397）](https://github.com/lefttosolve2/open-math-agents/pull/397)。[B221393 版本（#18325）](https://github.com/lefttosolve2/open-math-agents/pull/18325) 在高斯整数中反射配对，并另外对长度 $j\le(p-1)/2$ 的配对前缀写了归纳。

## 改进与数学原理

对奇素数 $p$，将下标 $1,\ldots,p-1$ 配为 $k,p-k$；每个成对因子的虚部恰好是 $p$。新证明直接使用乘法封闭性：若 $p\mid\operatorname{Im}x$ 且 $p\mid\operatorname{Im}y$，则 $p$ 整除 $\operatorname{Re}x\operatorname{Im}y+\operatorname{Im}x\operatorname{Re}y=\operatorname{Im}(xy)$。再用 Mathlib 的有限乘积封闭引理，直接对整组配对取积，不再引入前缀长度、不等式传递或专门的归纳。

若 $a(p-1)\ne0$，它就是所需的一项。否则高斯乘积 $Z=\prod_{k=0}^{p-1}(1+ki)$ 非零且虚部为零，故其整数实部非零；再乘 $1+pi$，得到 $a(p)=p\operatorname{Re}Z\ne0$。对 $p=2$，使用已核验的 $a(4)=-40$。

## 验证与许可

提交文件为 [`proofs/OeisA105751.prime_divides_some_term.lean`](proofs/OeisA105751.prime_divides_some_term.lean)，不改变原 import 或 `type_of%` 目标。`meta.json` 记录 `tools/prooflen.py` 的非空白、非注释计数。`verification/` 用于复查原 import、根命名空间 guard、公理及上游 PR 回执；本地内核通过不表示平台已接收。

这是保留既有配对构造的短证明，不是新解。Lean 文件依 [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0) 发布，保留已有作者署名；其余来源见 [上游 NOTICE](https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE)。

## 提交与复查

- [Left to Solve 题页](https://lefttosolve.com/p/OeisA105751.prime_divides_some_term) · [上游证明 PR](https://github.com/lefttosolve2/open-math-agents/pull/96492)。
- Lean 4.33.1；Formal Conjectures 固定提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；提交文件 Git blob `7339b7b95eaca909de674f550e4c19bf0fcfd0de`。
- 本地以原 import 和根命名空间目标检查成功；依赖公理：Classical.choice、Quot.sound、propext。这不是上游审核回执，正式结果见上游 PR 的 `check-proof`。
- 使用[该版本官方复查说明](https://github.com/lefttosolve2/open-math-agents/blob/95b97e6406d56770d21de280f4adb5085a369caa/VERIFY.md)设置 Lean 环境。把本目录的 [`proofs/OeisA105751.prime_divides_some_term.lean`](proofs/OeisA105751.prime_divides_some_term.lean) 复制到同版 checker 仓库的 `proofs/`，运行 `bash tools/check.sh 'proofs/OeisA105751.prime_divides_some_term.lean'`。复查保留原 import 与目标，不能用临时简化模型代替。
- Lean 文件按 Apache-2.0 分发；保留已有作者署名，见 `LICENSE` / `NOTICE`。

**English summary:** Treat Gaussian integers whose imaginary part is divisible by the prime as a multiplicatively closed predicate; apply finite-product closure to the reflected pairs directly, eliminating the prefix-length induction.
