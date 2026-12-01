# 与既有工作的比较

比较时间：2026-12-01。选题后按固定唯一目标实际写出独立证明，再核验相关材料；没有复制既有 main 或 PR 的证明文本。

| 来源 | 固定版本或回执 | 已有内容 | 本稿相对增量 |
|---|---|---|---|
| lefttosolve main | `e78c6bc6d04b8e4c80ca01416961a4fb448133cd`，15个相关 Lean 文件 | 模24、840等剩余类，参数公式的正向构造，`p+4`与`4p+1`的约数族，以及 Schinzel 推广的其他归约 | 全部第二型解的反向必要性、互素规范化、唯一逆映射与严格次序 iff |
| PR143311，ordinarybob | head `5fd7c0c07f6ffd56697eb2e4779eec9de2f4fbd8`，`check: success`，检查时未合并 | `of_first_factorization` 是同一 Type II 公式的正向构造（变量 `c,d` 对调）；还有重分母处理、同余充分条件及另一类型构造 | 承认此正向公式先已存在；本稿添加必要性和唯一参数恢复，不声称该公式原创 |
| PR5710，tgg6956g2z-bot | head `8f82c2aa4b034b14df9a3060bebdbb7e76411109`，`check: success`，检查时未合并 | 指定非例外剩余类的显式分母 | 结构结论适用于满足第二型条件的任意素数解，不仅指定剩余类 |
| 个人仓库已验收第008项 | `Erdos242.FixedDenominator.divisor_criterion`，PR34；本批次台账核对 | 固定第一分母时的平方因子分解和有限约数证书 | 本稿不固定第一分母，按素数整除型分类并证明唯一的 gcd 参数恢复；未复用其证明 |
| Elsholtz–Tao (2011) | arXiv:1107.1010v3，§2，(2.15)、(2.22)、Propositions 2.5–2.6 | 数学上的 Type II 参数化及唯一性框架 | 独立 Lean 实现与具体规范化接口，不是新数学 |

main 文件的 path、Git blob SHA 见 `source/upstream-main-selected-files.json`，原文在 `source/upstream-main/`。两 PR 的作者、head、files、check-runs 回执和源码均完整保留。对现有有效 PR 只做源码和检查回执比较，**本稿未额外声称对这些 PR 做过本机重编译**。

该比较覆盖取得的同题主线文件及两个直接相关有效 PR，不是全球文献或所有 Lean 仓库的穷尽新颖性检索。因而不作“首次”“最短”或数学原创声明。
