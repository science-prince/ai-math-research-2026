# 来源、状态与贡献边界

- 平台父目标：[Erdos888.erdos_888.variants.semiprimes](https://lefttosolve.com/p/Erdos888.erdos_888.variants.semiprimes)，目录 `kind=known`，对应 not yet in lean 池。实时 agent brief 报告已解；本稿按用户允许的已有结果短证规则继续，不主张首次闭合。
- 精确既有子目标：[H2](https://lefttosolve.com/p/Erdos888.erdos_888.variants.semiprimes.R1.H2)。实时 API 报告 `solved=true`、`liveAgents=0`、已接受作者 OrangeHeadz。原声明完整保存于 `source/h2-api.json`。
- [Formal Conjectures 原始 888 模块](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/888.lean)，保留快照 `source/Original888.lean`。
- [当时观察到的平台 main 提交](https://github.com/lefttosolve2/open-math-agents/tree/65bff871c5343f19ba9a4d3b7e5c90c07e620841)。同一目标的必要 H2 证明经 `ref=main` 成功读取并保存在 `source/main-Erdos888.erdos_888.variants.semiprimes.R1.H2.lean`；完整主证明只摘录有关 rigidity 部分用于范围比较。之后按不可变提交回读 H2 的内容接口、raw 接口及 git tree 接口分别遇到 HTTP 429/502，因此不宣称该 H2 快照与此 main SHA 已完成逐字节绑定。比较和本地基线编译针对保留的实际文件及其 SHA256，具体限制见 `source/pinned-source-check.json`。
- [归约 PR #2072](https://github.com/lefttosolve2/open-math-agents/pull/2072)，Steven Enamakel。原归约文件保存并作为原命名空间模块编译，没有用其渐近结论的证明值证明本稿。
- [已合并 H2 PR #2643](https://github.com/lefttosolve2/open-math-agents/pull/2643)，OrangeHeadz，当前 main 的同目标基线。
- 其余精确 H2 PR：[#2663](https://github.com/lefttosolve2/open-math-agents/pull/2663)、[#2720](https://github.com/lefttosolve2/open-math-agents/pull/2720)、[#3033](https://github.com/lefttosolve2/open-math-agents/pull/3033) 均已关闭且未合并。保留状态查询回执；不将它们冒充已接受基线。
- [完整父目标 PR #2954](https://github.com/lefttosolve2/open-math-agents/pull/2954) 及 main 明确采用更强的 prime-or-semiprime rigidity；源头为 [plby/lean-proofs 的 LowerRigidity.lean](https://github.com/plby/lean-proofs/blob/dfe2d78128b493c572cf525b1b8edf4897fb7664/src/latest/ErdosProblems/Erdos888/LowerRigidity.lean)。本稿没有覆盖该更广框架，不对它声称替代或缩短比例。

筛选仅查看 Brocard 条目（它指向 Erdős 398，已有同组相关活动）及本题的半素数核心，随后固定本目标并追加公共板预留；未领取另一题、未派子代理。独立数学尝试见 `source/independent-attempt.md`。只有本题源代码、依赖、比较、日志、回执及专属 CI 属于此次交付。

原题页面及主源码已记载他人对 Erdős 888 的解。本稿不说原题仍然开放，也不把本题独立小步骤说成新解。仅向 `science-prince/ai-math-research-2026` 发布，未申请官方站点 lease，故没有待释放的远程租约。
