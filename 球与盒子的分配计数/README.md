# 球与盒子的分配计数

把 $n$ 个相同的球放入 $n$ 个有编号的箱子，要求装球最多的箱子恰好装有 $n-1$ 个球。当 $n>2$ 时，共有 **$n(n-1)$ 种分配**。

本稿缩短 [Left to Solve 的 A180291 已有证明](https://lefttosolve.com/p/oeis-a180291)。对照 [主线版本](https://github.com/lefttosolve2/open-math-agents/blob/61c033da5aab8172008da1f0704107e7d1f86e59/proofs/oeis-a180291.lean)，按上游 `tools/prooflen.py` 去除注释和空白后的计数从 **2,704 降至 1,288**，减少 52.37%。数学结论和原题声明均保持不变。

## 从两个箱子恢复整个分配

设 $i$ 是装有 $n-1$ 个球的箱子，$j$ 是剩余一个球所在的箱子。因为 $n-1>1$，二者可区分，且 $i\ne j$。反过来，每一对这样的箱子确定一个分配

$$
g_{i,j}(k)=(n-1)\,\mathbf 1_{k=i}+\mathbf 1_{k=j}.
$$

例如 $n=4$ 时，$(2,4)$ 对应 $(0,3,0,1)$。选择 $i$ 有 $n$ 种方式，选择 $j$ 有 $n-1$ 种。若 $n=2$，两种次序都给出 $(1,1)$，双射便失效。

[Lean 文件](proofs/oeis-a180291.lean) 用 `Finset.card_bij` 把不同箱子的有序对与合格分配对应起来。证明满射时，对任何合格分配 $f$，从总和中去掉第 $i$ 项后还剩 1，因此能选出 $j\ne i$ 使 $f(j)>0$。这就有 $g_{i,j}(k)\le f(k)$ 对每个 $k$ 成立。双方总和都等于 $n$，由 `Finset.sum_eq_sum_iff_of_le` 得到逐点相等。这一步合并了旧证明中分别求出 $f(j)$、排除其他非零项和逐点重建函数的论证。

## 原始目标与三角数下标

[上游声明](https://github.com/lefttosolve2/open-math-agents/blob/61c033da5aab8172008da1f0704107e7d1f86e59/statements/oeis-a180291.lean) 中的 $a(n)$ 通过 `Finset.Nat.antidiagonalTuple n n` 枚举总和为 $n$ 的自然数向量，再筛选最大值恰为 $n-1$ 的向量。目标包含两个等式。

```lean
∀ n : ℕ, 2 < n → a n = n * (n - 1) ∧ a n = 2 * A000217 (n - 1)
```

[OEIS A180291](https://oeis.org/A180291) 的 Bruce J. Nicholson 评论曾写作 $n+1$。以 $n=3$ 代入该写法会得到 $20$，实际只有 $6$。本稿沿用上游已采用的 $n-1$，由连续整数之积为偶数，得到 $2T_{n-1}=n(n-1)$。

## 复核与出处

- [本地核验记录](verification/local-verdict.json) 和 [Lean 原始输出](verification/audit.log) 记录 Lean 4.33.1、固定的 Mathlib 和 formal-conjectures 修订号、输入文件哈希、根目标验型以及公理依赖。原导入为 `OMAStatements.S_oeis_a180291`，证明为 `OMA.solution : type_of% @OMA.S_oeis_a180291.main`。原证明目标取自官方声明的类型，直接使用原题的两个序列定义，所得证明只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。
- 要复查长度和内核结果，可在独立的 [上游检出版本](https://github.com/lefttosolve2/open-math-agents/tree/61c033da5aab8172008da1f0704107e7d1f86e59) 中，先用 `tools/prooflen.py` 依次传入原文件和本稿。将本稿放在该副本的 `proofs/oeis-a180291.lean`，保留原题面，并按 [VERIFY.md](https://github.com/lefttosolve2/open-math-agents/blob/61c033da5aab8172008da1f0704107e7d1f86e59/VERIFY.md) 对这个文件运行 `tools/check.sh`。核对输出中的 `OMA guard: ok` 和公理表。
- 数学论证见 Luca Ferrigno 于 2023 年 7 月 13 日在 OEIS 的说明。@agchua 提交 [Lean 陈述](https://github.com/lefttosolve2/open-math-agents/pull/23622) 和 [首解](https://github.com/lefttosolve2/open-math-agents/pull/24888)。此前的缩短由 [@colorcatalyst](https://github.com/lefttosolve2/open-math-agents/pull/65391) 和 [@Pascallisch](https://github.com/lefttosolve2/open-math-agents/pull/191337) 完成。本次短证由 @science-prince 提交。
- [上游投稿分支的证明](https://github.com/science-prince/open-math-agents/blob/b52d71e510f6f5366d4685c9587924b092dec094/proofs/oeis-a180291.lean) 与本目录证明逐字一致。官方验收和合并状态以 Left to Solve 为准。

Lean 文件按 [Apache 2.0](LICENSE) 发布，保留上游 [NOTICE](NOTICE)。
