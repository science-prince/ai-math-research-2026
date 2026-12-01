# 来源、同目标范围与归属

## 固定目标与来源状态

- 唯一固定目标：`AgohGiuga.FourPrimeFactors.classification`。只审看一个候选；没有第二题。
- 源父题：`https://lefttosolve.com/p/AgohGiuga.agoh_giuga`，2026-12-01 实时 agent brief 标为 find a proof。保留原模块 `FormalConjectures.Wikipedia.AgohGiuga`。
- 同模块的 1000 位界已解：agent brief 指向原 PR 1349；保留此状态，不以该父界认领本次结果。
- 固定原题源 pin：google-deepmind/formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。
- 独立推导、公开板预留、首份证明草稿先于下载参照证明；既有源码仅用于归属和避免错误贡献声明。

## 实际查阅范围

2026-12-01 从 GitHub API 固定了 lefttosolve2/open-math-agents main `14b7c849dae93e60ba1dda429d57581add9321ff`。完整返回和每个下载源的 SHA256 见 `upstream-main.json` 与 `main-source-receipt.json`。

1. main `AgohGiuga.isWeakGiuga_iff_sum_primeFactors.lean`：原作者标注 **@TheWaler**；给出通用幂和、局部整除、整数倒数和之间的桥接。它没有列举四素因子解，且本稿没有复制该证明。下载文件保留原署名。
2. main `AgohGiuga.agoh_giuga.variants.le_primeFactors_card_of_isStrongGiuga.lean`：复用 @TheWaler 的强 Giuga 特征，给出九素因子下界。该下界适用额外 Carmichael 条件，强于本稿的 Korselt 排除推论；不是本稿四素因子弱条件的双向分类。
3. main 1000 位界文件实际证明更强 13000 位下界，使用 normal-set 框架和有限证书。源码中的 858 片段出现在大整数/证书数据；以独立单词检索未得到四素因子分类。文件保留原始头，不主张比此更短或更强。
4. 有效 PR **138264**，作者 **@vailKAKO**，head `dfb2fa72db27ec4b1c2d181fe09bae7582f50b19`：已知 27 素因子下界，承认 @TheWaler 的特征判据。其 check 运行 `46359741437` 的 API 状态 success。此处只核验记录与内容，没有重新编译整个 PR。
5. 有效 PR **122571**：缩短通用倒数和桥接，check 运行 `46319000398` 的 API 状态 success。此处没有以其 5816 字符与本稿做不公平长度比较。
6. 搜索 “Giuga four” 的 PR 19317、19409 均已合并，实际涉及模 4/8 的素因子计数、模 600/24 的归约和大规模下界，不是四个素因子的完整分类；相关 JSON 保存。

代码搜索 `1722 AgohGiuga` 返回 0；`858 AgohGiuga` 返回三个强 Giuga 位数界文件。相关 PR 列表保存于 `related-pr-search.json`。这些是有范围的当前检索，不能证明全球不存在同目标 Lean 证明。因此只主张独立形式化，不主张“首次”或“最短”；不存在可据此声称的短证百分比。

## 数学归属

Giuga 的局部判据、倒数和判据及 Carmichael 特征属于经典理论。Formal Conjectures 原文件引用 G. Giuga、E. Bedocchi、D./J. M./P. B. Borwein 与 R. Girgensohn、V. Tipu。PR 138264 还引用 Borwein、Maitland、Skerritt (2013), section 2，原参考网址 `https://carmamaths.org/resources/jon/giuga2013.pdf`。本次未成功通过网页工具读取该论文，不把论文具体结论当作新核验依据。

本稿的互素合并、分母界和 `(r-6)(s-6)=35` 路线是独立编写的 Lean 证明。已知结果的形式化与新数学结果严格区分。原始幂和 `IsWeakGiuga` 的通用桥接已存在，但没有在本稿假借未证明的源声明；本稿六入口的传递公理审计是判断实际依赖的依据。

## 许可

本稿及原 Formal Conjectures 快照使用 Apache-2.0。open-math-agents 许可证 API 回执保存为 `upstream-license-api.json`；参照源保留其作者说明与归属，均与本稿证明分离存放。外部代码未计为本稿原创贡献。
