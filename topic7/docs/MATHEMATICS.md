# 完整数学证明

设 n 是正的 4 的倍数。对 n 位布尔输入 x，令 w 是其中 1 的个数。Nisan 函数 f(x) 在 w=n/2 或 w=n/2+1 时为 1，其余为 0。局部敏感度 s(f,x) 是翻转一个输入位后使函数值变化的位置数，全局敏感度是所有输入的局部敏感度最大值。目标为 s(f)=n/2+2。

写 n=4m，故 m≥1。翻转一个 1 使 w 减 1，翻转一个 0 使 w 加 1，因此局部敏感度只依赖 w：

| 汉明重量 w | 局部敏感度 | 原因 |
|---|---:|---|
| 2m−1 | 2m+1 | 任一 0 翻成 1 都进入接受层 |
| 2m | 2m | 任一 1 翻成 0 都离开接受层 |
| 2m+1 | 2m−1 | 任一 0 翻成 1 都离开接受层 |
| 2m+2 | 2m+2 | 任一 1 翻成 0 都进入接受层 |
| 其余允许重量 | 0 | 翻转一位前后都不进入接受层 |

每项都不超过 2m+2。又因 m≥1，有 2m+2≤4m，可选取恰有 2m+2 个 1 的输入，此时局部敏感度等于 2m+2。故全局敏感度恰为 2m+2=n/2+2。



## English argument

Write n=4m>0. For input weight w, the function accepts exactly w=2m and w=2m+1. A flipped one decreases w by one; a flipped zero increases w by one. The four potentially sensitive layers 2m−1, 2m, 2m+1, 2m+2 have sensitivities 2m+1, 2m, 2m−1, 2m+2 respectively. Every other allowed weight has sensitivity zero.

All these numbers are at most 2m+2. Since m≥1, an input of weight 2m+2 exists in dimension 4m and has exactly 2m+2 sensitive one-bits. The lower and upper bounds agree, so s(f)=2m+2=n/2+2.

The Lean helper wf verifies the change in weight under a flip, ni normalizes the accepting layers, sf gives the exact local formula, and OMA.solution proves the global upper bound and constructs an input attaining it.
