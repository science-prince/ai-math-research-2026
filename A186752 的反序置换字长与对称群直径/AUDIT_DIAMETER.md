# A186783 的全排列直径能否用于 A186752？

**审计结论（2026-12-02）**　能用于官方目标的直径一侧。设 $n=m+2\ge4$，$B=\binom n2$。公开 Lean 根定理给出全部 $n!$ 个置换的直径 $B$，其取等见证是 $H=[1,0,n-1,n-2,\ldots,2]$。A186752 左侧用的是另一个置换，即标准反转 $S=[n-1,n-2,\ldots,0]$。Antiufeev 的纸本定理 1 另给出 $d(1,S)=B-2$。两项合起来在数学上推出官方等式 `a m + 2 = diam m`。本次核对了公开证明源码、登记记录和小阶穷举；官方目标的 Lean 移植与本地全量重编均不在此次核验范围。[官方目标][oma752] · [公开 Lean 根][root] · [Antiufeev 定理 1][anti1]

## 1. 官方目标到底对什么取最大值

官方仓库固定提交 `4eef5fd3845b359f8ae71ff554166236dfbe0d9f`。`OMA.S_oeis_a186752.main` 的类型是 `∀ m : ℕ, 2 ≤ m → a m + 2 = diam m`。下表按同一文件第 26–42 行展开。[官方声明与定义][oma752]

| 官方符号 | 精确含义 |
|---|---|
| `gens m` | `Equiv.Perm (Fin (m + 2))` 中的列表 `[Equiv.swap 0 1, finRotate (m+2), (finRotate (m+2))⁻¹]`。三个字母每次各计 1 步。 |
| `len m g` | 对所有可行自然数词长 `k` 取 `sInf`。需要长度为 `k` 的具体置换列表 `w`，每个元素都在 `gens m` 中，且 `w.prod = g`。 |
| `a m` | `len m Fin.revPerm`。零基坐标为 $S(i)=n-1-i$。 |
| `diam m` | `Finset.univ.sup (len m)`。若把它记为 $M_{\rm all}$，`univ` 的元素就是 **全部** `Equiv.Perm (Fin n)`。`Mall` 并非官方需要额外求解的对象，也没有限定到反转的旋转轨道。 |

**默认值不能充当可达性证明。** 在官方固定版本的 Mathlib 中，`Nat.sInf_empty` 给出 `sInf (∅ : Set ℕ) = 0`。`Finset.univ` 含恒等置换，所以最大值确实由一个置换达到；但要把 `len` 解释为真实最短距离，还须说明每个置换有词。可令公开 `boundedRouting` 的起点为 `1`。也可直接用 $L^iXL^{-i}=(i\ i+1)$（$0\le i<n-1$），因为相邻对换生成 $S_n$。图端自然数 `diam` 是扩展直径 `ediam` 的 `ENat.toNat`，无穷也会变成 0；这里全点对有界路由同时排除了该情形。[Nat 的空下确界][nat] · [图直径定义][graphdiam] · [全点对路由][solution]

## 2. 公开 Lean 根、取等见证与验证等级

检查的是 Palomar 保存的作者提交 `9cffbfbab7e1d6f5be1012c3caf608478f5af5b6`。论文主定理明确同时断言“每个 $n\ge4$ 的直径是 $B$”和“从恒等到 $H$ 达到 $B$”。纸本描述有限例外时使用 C++ 验算；公开 Lean 包另有自己的证明入口和检查记录。[论文及版本][hex] · [论文 TeX 主定理，第 109–127 行][papertex] · [归档登记][registry]

| 待核对的命题 | 源码中实际成立的内容 |
|---|---|
| 对每个置换有长度 $\le B$ 的词 | `LRX.SharpDiameterTheorem` 本身只是 `ediam ≤ n.choose 2` 这一命题的定义。`LRX.sharp_diameter_all` 用已经证明的 `nonzero_lift_routing` 消去了中间归约的前提。`PalomarLRX.boundedRouting` 进一步输出对任意 `a b` 存在 `w : List (Fin 3)`，满足 `a * eval w = b` 且字数至多 $B$。[命题定义][metric] · [归约][reduction] · [消去前提][sharp] · [实际解答][solution] |
| 有指定置换达到上界 | `GraphBridge.target n` 定义为 `(List.finRange n).reverse.rotate (n-2)`。`walk_lower` 对到达它的**每条路**证明长度至少 $B$，`dist_lower` 取最短路。经 `LRX.ListBridge.graphIso` 转到置换图，再和全体上界合并即得 $d(1,H)=B$。唯一性不在根声明中。[见证与下界][lower] · [具体字母与图同构][bridge] |
| 全 $n$ 等式 | `LRX.exact_diameter_of_upper` 是带上界前提的引理。`LRX.exact_diameter_all` 实际传入 `sharp_diameter_all`。最终根 `LRXDiameter.exact_diameter (n) [NeZero n] (hn : 4 ≤ n)` 的结论为 `(LRX.graph n).diam = n * (n - 1) / 2`。`NeZero n` 由 `hn` 得到，根上没有尚待证明的组合假设。[中间引理][exact] · [闭合定理][sharp] · [发布根][root] |

**页面的等级与含义。** Hexagon v1（2026-11-12）标明 `Human understanding: some parts`。Palomar v1 登记字段是 `status = registered`、`trust.level = high`、`review.outcome = neutral`，机械验证时间为 `2026-11-10T18:05:02Z`，列出的复核内核为 `nanoda`。作者的 `formalization.yaml` 将独立人工评审列为 `unchecked`。这几项分别描述人工理解、声明的信任等级、登记审查和机械核验。[Hexagon 原页][hex] · [Palomar 版本记录][registry] · [作者元数据][metadata]

**检查对象可以复核。** `Challenge.lean` 的两个 `sorry` 是独立题面占位。`Solution.lean` 重新给出定义，导入 `LRX.SharpDiameterAll` 并给出两份证明。此次从归档源码重新计算的 `Challenge.lean` 与 `Solution.lean` 的 SHA-256 分别为 `5318fa2cc3f34bbd90d98c378f6aa21fc87cd2162744935fc0ac028b72c1dd07`、`6487070e231c2f98c2bd9ecf1118540b16e0df8b6dfb653f66fa210e8cfb7dfa`，两者均与登记值一致。公开日志列出的根依赖为 `propext`、`Classical.choice`、`Quot.sound`。归档使用 Lean 4.35.0，官方仓库目录固定的环境为 Lean 4.33.1；外部包的证明记录不能直接当作该版本下 A186752 的编译回执。[题面][challenge] · [解答][solution] · [公开公理日志][log] · [官方固定工具链][toolchain]

## 3. 把图直径接到标准反转还差哪一步

以一行表示 $p=[p(0),\ldots,p(n-1)]$，即**位置映到标签**。Lean 的乘法满足 $(p g)(i)=p(g(i))$。于是右乘 $L$ 左移列表一格，右乘 $R=L^{-1}$ 右移一格，右乘 $X$ 换首两格。`ListBridge.step_ofFn` 逐字母证明这个规则。若改记“标签所在位置”，必须同时取逆，$(pg)^{-1}=g^{-1}p^{-1}$。取逆等长不允许只在同一乘积中交换因子的位置。旋转全程逐步计费，状态保留首位。[字母定义][graph] · [一步作用与同构][bridge]

**最大值的桥。** 公共字母词映成官方置换列表，每个字母保留一个位置且 `prod` 相同。反过来，官方合法列表中每项都可选回一个字母。`word_of_walk` 将图路变成等长词，`word_edist_le` 给出词对应的距离上界。由可达性，官方 `len m g` 等于图的 $d(1,g)$。左平移保边，所以 $d(u,v)=d(1,u^{-1}v)$，对所有点对取最大正好等于对所有 $g$ 的 `Finset.univ.sup`。由此 `diam m = B`。[词与路][metric] · [从词到距离][graph] · [图直径根][root]

**反转的桥。** $H=SR^2$，即把标准反转右移两次。直接代入一行坐标，$H(i)=(1-i)\bmod n$。从 $S$ 追加 `RR` 得 $H$，故 $B=d(1,H)\le d(1,S)+2$。这一步只给出 $d(1,S)\ge B-2$。要得等号，还要一条到 $S$、长度至多 $B-2$ 的路，或一个独立的反转距离定理。[正式下界的端点][lower] · [论文主定理][papertex]

Antiufeev 的 arXiv:2601.08715v3 第 3 节定理 1 对 $Sr^{n-i}$ 给出**分段等式**，其中 $r=L$。令 $h=\lfloor n/2\rfloor$、$c=\lceil n/2\rceil$。对标准反转取题面允许的 **$i=n$**，此时 $r^{n-i}=1$ 且 $i\ge c+2$ 对每个 $n\ge4$ 成立。式中两项为 $c(c-1)-1$ 和 $h(h-1)-1$，末项为 $n-c=h$，故 $d(1,S)=c(c-1)+h(h-1)+h-2=B-2$。取 **$i=2$** 时端点为 $SR^2=H$，末项变为 $h+2$，故距离为 $B$。论文定理 2 据此给全图**下界**；从这一个反转轨道取最大本身没有控制其他置换。Uskov 等的全群上界补上了这一步。上述反转专值是纸本定理的代入，Palomar 登记的两个根只覆盖直径与有界路由。[定理 1][anti1] · [定理 2][anti2] · [作者说明独立下界只针对一个端点][papertex] · [登记的根][registry]

还有一条可检验的构造路线。Chervov 等 arXiv:2502.18663v3 的命题 4.1 式 (5) 写出到 $H$ 的词，末段为 $R^h$。按式逐字计数为 $2\sum_{i=1}^{h-\delta}i+2\sum_{i=1}^{h-1}i+h=B$（偶数 $n$ 取 $\delta=1$，奇数取 0）。$h\ge2$，删掉末两字母就到 $S$，长度 $B-2$。我按官方右乘方向执行了原式，$4\le n\le12$ 的完整词与截短词都得到预期端点。论文把式 (5) 的证明留待别处，故这项执行只作方向与构造的复核。该文第 4.3 节给任意置换的上界是 $B+3n$。[命题 4.1 与式 (5)][early] · [第 4.3 节][earlyupper]

## 4. 两个反例与独立穷举

- **把右乘换成左乘会换掉见证。** 在 $S_5$ 中，$S=[4,3,2,1,0]$，$SR^2=[1,0,4,3,2]$ 的最短长度是 10，而 $R^2S=SL^2=[2,1,0,4,3]$ 的最短长度是 9。标准反转本身的长度是 8。三个状态处在同一旋转轨道，自由旋转或只搜索轨道代表会丢掉这些差别。
- **官方 A186783 联合声明另有坐标错误。** 其最后一项把 $i\ge2$ 处写成自然数 `n + 2 - i.val`。令 $i=2$，输出就等于 $n$，超出 `Fin n`。正确见证在此处输出 $n-1$，尾部公式应为 $n+1-i$。固定提交中的 `OMA.disproof` 正是取 `n=5`、取到最大值的 `g`、再代 `i=2` 得矛盾。它反驳的是五项合取中的最后一项，可以与第一项直径公式同时成立。A186752 的目标直接用 `Finset.univ.sup`，没有引入这条错误的坐标式。该提交的 A186752 声明文件仍含题面 `sorry`，同提交路径 `proofs/oeis-a186752.lean` 返回 404。[A186783 官方合取][oma783] · [实际反证源码][disproof] · [A186752 官方目标][oma752]

本次 BFS 从恒等一行排列出发，对每次出队的列表依次做左移一格、右移一格、交换首两格；每个完整列表只在第一次出现时记录距离。**每行均访问了 $n!$ 个不同状态**，表内最大值从全体距离中取得。$n=3$ 给出范围外反例，$d(1,S)+2=4$ 而直径为 2。

| $n$ | 访问状态数 | $d(1,S)$ | $d(1,SR^2)$ | 全体最大值 | 达到最大值的状态数 |
|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 1 | 1 | 1 | 1 |
| 3 | 6 | 2 | 1 | 2 | 2 |
| 4 | 24 | 4 | 6 | 6 | 1 |
| 5 | 120 | 8 | 10 | 10 | 1 |
| 6 | 720 | 13 | 15 | 15 | 1 |
| 7 | 5,040 | 19 | 21 | 21 | 1 |
| 8 | 40,320 | 26 | 28 | 28 | 1 |
| 9 | 362,880 | 34 | 36 | 36 | 1 |

[oma752]: https://github.com/lefttosolve2/open-math-agents/blob/4eef5fd3845b359f8ae71ff554166236dfbe0d9f/statements/oeis-a186752.lean#L26-L42
[oma783]: https://github.com/lefttosolve2/open-math-agents/blob/4eef5fd3845b359f8ae71ff554166236dfbe0d9f/statements/oeis-a186783.lean#L55-L64
[disproof]: https://github.com/lefttosolve2/open-math-agents/blob/4eef5fd3845b359f8ae71ff554166236dfbe0d9f/proofs/oeis-a186783.lean#L3-L9
[toolchain]: https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lean-toolchain
[nat]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Order/Lattice/Nat.lean#L55-L69
[graphdiam]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Diam.lean#L259-L271
[hex]: https://hexagonmath.org/2611.00333v1
[papertex]: https://hexagonmath.org/api/v1/works/2611.00333v1/source?path=lrx_diameter.tex
[anti1]: https://arxiv.org/html/2601.08715v3#Thmtheorem1
[anti2]: https://arxiv.org/html/2601.08715v3#Thmtheorem2
[early]: https://arxiv.org/html/2502.18663v3#S4.SS1
[earlyupper]: https://arxiv.org/html/2502.18663v3#S4.SS3
[registry]: https://data.palomar-registry.org/entries/PALOMAR-2026-11-10-000010-v1.json
[metadata]: https://github.com/PalomarArchive/snow-ghost--lrx-lean--49af8803720c/blob/9cffbfbab7e1d6f5be1012c3caf608478f5af5b6/formalization.yaml#L62-L108
[challenge]: https://github.com/PalomarArchive/snow-ghost--lrx-lean--49af8803720c/blob/9cffbfbab7e1d6f5be1012c3caf608478f5af5b6/Challenge.lean#L28-L54
[solution]: https://github.com/PalomarArchive/snow-ghost--lrx-lean--49af8803720c/blob/9cffbfbab7e1d6f5be1012c3caf608478f5af5b6/Solution.lean#L20-L64
[root]: https://github.com/PalomarArchive/snow-ghost--lrx-lean--49af8803720c/blob/9cffbfbab7e1d6f5be1012c3caf608478f5af5b6/LRXDiameter.lean#L15-L23
[sharp]: https://github.com/PalomarArchive/snow-ghost--lrx-lean--49af8803720c/blob/9cffbfbab7e1d6f5be1012c3caf608478f5af5b6/LRX/SharpDiameterAll.lean#L10-L27
[reduction]: https://github.com/PalomarArchive/snow-ghost--lrx-lean--49af8803720c/blob/9cffbfbab7e1d6f5be1012c3caf608478f5af5b6/LRX/UpperReduction.lean#L15-L37
[exact]: https://github.com/PalomarArchive/snow-ghost--lrx-lean--49af8803720c/blob/9cffbfbab7e1d6f5be1012c3caf608478f5af5b6/LRX/ExactDiameter.lean#L41-L64
[graph]: https://github.com/PalomarArchive/snow-ghost--lrx-lean--49af8803720c/blob/9cffbfbab7e1d6f5be1012c3caf608478f5af5b6/LRX/Graph.lean#L24-L89
[metric]: https://github.com/PalomarArchive/snow-ghost--lrx-lean--49af8803720c/blob/9cffbfbab7e1d6f5be1012c3caf608478f5af5b6/LRX/WordMetric.lean#L18-L72
[bridge]: https://github.com/PalomarArchive/snow-ghost--lrx-lean--49af8803720c/blob/9cffbfbab7e1d6f5be1012c3caf608478f5af5b6/LRX/ListBridge.lean#L40-L93
[lower]: https://github.com/PalomarArchive/snow-ghost--lrx-lean--49af8803720c/blob/9cffbfbab7e1d6f5be1012c3caf608478f5af5b6/GraphLower.lean#L26-L52
[log]: https://github.com/PalomarArchive/snow-ghost--lrx-lean--49af8803720c/blob/9cffbfbab7e1d6f5be1012c3caf608478f5af5b6/provenance/palomar-verification.log#L4-L21
