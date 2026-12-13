# 相邻合数之差

[OEIS A073783](https://oeis.org/A073783) 记录相邻两个合数的差。[Left to Solve](https://lefttosolve.com/p/oeis-a073783) 的精确目标要求证明，对每个 $n\ge 1$，这一差值等于 [A065310](https://oeis.org/A065310) 的第 $n+1$ 项。

## 为什么会相等

记 $c_n$ 和 $p_n$ 分别为第 $n$ 个合数和第 $n$ 个素数，下标从 1 开始。记 $\pi(j)$ 为不超过 $j$ 的素数个数，$C(j)$ 为不超过 $j$ 的合数个数。对 $j\ge 1$，从 2 到 $j$ 的每个整数恰属其中一类，因此

$$j-\pi(j)=1+C(j).$$

[A065308](https://oeis.org/A065308) 的第 $j$ 项是 $p_{j-\pi(j)}$。素数的编号唯一，所以这一项等于 $p_{n+1}$ 当且仅当 $C(j)=n$。第 $n$ 个合数恰好是计数第一次达到 $n$ 的地方，下一次增加发生在 $c_{n+1}$。这样的 $j$ 组成区间 $[c_n,c_{n+1})$，共 $c_{n+1}-c_n$ 个。按定义，这正是 A065310 的第 $n+1$ 项。

例如 $c_1=4,c_2=6$，只有 $j=4,5$ 时取到第二个素数 3，两次出现与差值 $6-4=2$ 一致。Lean 还单独处理了 $j=0$，保证自然数截断减法不会多算一项。

## Lean 短证明

[提交稿](proofs/oeis-a073783.lean) 直接使用合数谓词和 Mathlib 中的 `Nat.count` 与 `Nat.nth`，省去把 0、1 纳入非素数序列再平移两位的证明。相对[上游对照稿](https://github.com/lefttosolve2/open-math-agents/blob/61c033da5aab8172008da1f0704107e7d1f86e59/proofs/oeis-a073783.lean)，官方 `prooflen.py` 计数由 2676 变为 1094，减少 59.12%。

R. J. Mathar 提出恒等式。EmircanEsen 给出[正式陈述](https://github.com/lefttosolve2/open-math-agents/pull/13058)及[首个 Lean 证明](https://github.com/lefttosolve2/open-math-agents/pull/17791)，Pascallisch [缩短了证明](https://github.com/lefttosolve2/open-math-agents/pull/190907)。本次由 science-prince 改写证明，保留 [Apache 2.0 许可](LICENSE) 和 [原项目声明](NOTICE)。

## 核验

[本机回执](verification/local-verdict.json) 记录了 Lean 4.33.1 的原始导入、官方内核类型检查、传递公理与文件校验值。[上游 PR](https://github.com/lefttosolve2/open-math-agents/pull/281974) 的检查和合并状态以平台为准。

在已准备好所锁定 Mathlib 缓存的 Linux 环境，进入本目录执行 `lake env bash verify.sh`。脚本对固定版本的[上游陈述](https://github.com/lefttosolve2/open-math-agents/blob/61c033da5aab8172008da1f0704107e7d1f86e59/statements/oeis-a073783.lean) 核验 SHA-256，再以原模块名编译。陈述自带的待证占位会产生警告。[独立审计](verification/ExactAudit.lean) 检查根命名空间下的类型及显式命题，并核对证明只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。
