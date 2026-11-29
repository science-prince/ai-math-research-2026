# 证明解读 · Proof explanation

## 中文

围长是图中最短简单环的边数。六环图 C₆ 的显式六边形环给出围长至多为 6。由于这个环存在，图中有一个长度恰等于围长的简单环。 [固定命题](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/WrittenOnTheWallII/Test.lean#L421-L423)

若围长小于 6，这个简单环就是长度小于 6 的闭游走。Lean 展开 `IsCycle` 和 `IsTrail` 的定义，对这些有限的闭游走执行内核判定，验证没有一条是简单环。由此得到围长至少为 6，两侧界合起来即为 6。

短证明直接判定短闭游走能否满足完整的 `IsCycle` 条件，省去了从环假设逐项提取路径与长度条件的步骤。 [官方验收的证明](submission/WrittenOnTheWallII.Test.C6_girth.lean)

## English

The explicit circuit around the six-cycle gives the upper bound of 6. Its existence also lets Lean choose a simple cycle whose length equals the girth. If the girth were below 6, that cycle would be a closed walk of length less than 6.

The proof unfolds `IsCycle` and `IsTrail` and uses kernel reduction to check the finite set of such walks. None forms a simple cycle, so the girth is at least 6. The shorter proof checks the entire cycle condition directly. [Accepted Lean source](submission/WrittenOnTheWallII.Test.C6_girth.lean)
