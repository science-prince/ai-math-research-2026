# 第 55 题：平衡切分到底有多常见？

## 精确口径与已验范围

固定 2n 个**有标号**的顶点。只考虑无向、无环、无重边的二分图。孤立点和不连通的图都算，能有多种划分的图只算一次。B 是能找到一组 n 对 n 划分的图数，T 是二分图总数，P(n)=B/T。

- 官方 [mo-116884](https://lefttosolve.com/p/mo-116884) 的目标为 n≥30 时 P(n)≤5/9。原问：[MathOverflow 116884](https://mathoverflow.net/questions/116884)。官方已有他人证明，不主张首解。
- 本目录的三个独立回放文件从 Lean 4.33.1 的 Init 出发，不调用 Mathlib，不把图数量或概率结论作为假设。它们分别在自己文件中穷举真值函数和关系的形式，证明遍历无重复且完备，再对所有 n 作符号计数。这里“穷举”是证明枚举器的性质，而不是实际列出 60 个点的所有图。
- Independent.lean：n≥21 已有 P(n)≤5/9。
- Tripod.lean：n≥30 则 P(n)≤25/52≈48.076923%。不仅不能占“几乎全部”，还不到一半。
- Peak.lean：P(30)>1201/2500=48.04%；所有 n≥31 则 P(n)≤1201/2500。末尾定理 Cuts.peak 直接交叉相乘，证明在全部 n≥30 中唯一最坏情形是 n=30，即 60 个顶点。先前团队已经在纸面证明过这个极值，此次将其形式化。
- 这些是等价枚举模型中的定理，不是官方 SimpleGraph/Finset 文件获验。目录上层的官方短证候选须单独核验，不能把这里的成功代替官方检查。

## 三个锚点为什么管用？

先钉死一个小侧 A、另一侧 C。用 m=|A|，k=|C|。每个 C 点独立选择自己在 A 里的邻居集合，得到 2^(mk) 个图。现在设同一张图还存在别的合法划分，并且它把 A 内的一些点拆开了。

在 A 里定三个锚 u、v、w。如果三个锚在新划分中不同色，就选少数色的锚作为 x；如果三个同色，就从其他点中选一个异色的 x。对指定的 x，我们在另外两个与它异色的锚 y,z 上不需要再做组合枚举：x=u 时固定 (v,w)，x=v 时固定 (u,w)，其余固定 (u,v)。按上述规则选择 x 时总会有一对奏效。

任何 C 点都不能同时连接 x 和 y，也不能同时连接 x 和 z，否则新划分中 x、y 或 x、z 会被迫同色。三条连接的 8 种模式，只剩 5 种：不接 x 有 4 种，接 x 则另两条都不能接。于是对于给定 x，允许的列最多 5·2^(m−3) 个。再对 m 个 x 取并集，能拆开 A 的图比例至多 m·(5/8)^k。这里没有假设不同 x 之间相互独立。

对偏差 j∈{1,2,3} 的划分 (n−j,n+j)，无论哪一侧，m≤k+6。n≥30 时 k≥27，单侧损失不超过 1/9000；n≥31 时 k≥28，损失不超过 1/15000。因为 (k+6)(5/8)^k 递减，只须起点整数比较。对两侧相加，至少 4499/4500（第二种情况为 7499/7500）的图不会被其他合法划分拆开任一侧。

## 精确计数如何防止重复？

记 N_j = C(2n,n−j) · 2^(n²−j²)。任何平衡图至少有两个有序平衡划分（互为补集），所以 B≤N_0/2。上面的好图若来自不平衡的固定切分，所有正大小且至多 n 的合法侧只能是原来的小侧。故不同小侧的好图互不重叠，也绝不是平衡图。设 U=T−B，就有 U≥ρ(N_1+N_2+N_3)，其中 ρ 为上段保留比例。因而

    U/B ≥ ρ · n/(n+1) · [1 + (n−1)/(8(n+2)) · (1+(n−2)/(32(n+3)))].

各因子都随 n 增大。对 30 与 31 分别用相应 ρ 代入，给出的 P(n) 上界约为 0.480760987 与 0.480393866。Lean 文件通过整数交叉相乘得到较易读的 25/52 和 1201/2500。

在 n=30 反向估计：固定平衡切分时每侧都是 30，故可用 ρ=7499/7500；每个好图恰有两个有序平衡划分，所以 B≥(7499/15000)·C(60,30)·2^900。每张非平衡二分图至少有一组大小 <30 的合法小侧，所以

    U ≤ Σ_{k=0}^{29} C(60,k) · 2^(k(60−k)).

含 k=0 不影响有效性。Lean 通过删除一个顶点证明相邻层的计数递推，最后直接由内核归约上面 30 项与相应整数不等式，推出 P(30)>48.04%。没有引入外部计算结果。独立 Python 算术复查所得更精确下界约 0.48066805；历史精确枚举约 0.48070135 只作比较，不是 Lean 的输入。

## Replay

Use Lean **4.33.1**. Each file is self-contained and should be checked as a separate module; do not import all three into one namespace simultaneously.

    lean -j1 -DwarningAsError=true Independent.lean
    lean -j1 -DwarningAsError=true Tripod.lean
    lean -j1 -DwarningAsError=true Peak.lean
    python3 -I -B arithmetic.py

The Lean logs are from direct replays after saving. Each reported theorem depends only on propext, Classical.choice and Quot.sound. The code counts labeled relations, not isomorphism classes. A cut requires symmetry and opposite truth values at every edge, which also excludes loops. Every relation is generated once by the proved duplicate-free chart enumeration, so a graph with several possible cuts is still counted once. The arithmetic script just cross-checks the bounds; its optional prior table read does not enter any theorem.
