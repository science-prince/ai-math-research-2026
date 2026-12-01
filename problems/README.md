# 题目研究目录

本目录按题目名称收录可复现的 Lean 研究，并记录 Left to Solve 上的相关提交和验证状态。

下表记录已发布的题目及其验证结果。

| 题目 | 贡献类型 | Left to Solve 记录 | 验证 | 可复现工程 |
|---|---|---|---|---|
| Erdős 151：K₄-free 图的团横截数 | 严格 Hall、非正则关联桥、带误差比较界与显式图证书；完整猜想未解 | 原题研究笔记 #732159、#733169；无根证明 PR | 30 个部分定理通过本地 Lean 与公理审计 | [题目与复现步骤](erdos151-clique-free-four/README.md) |
| 初始 EHS 数（Erdős 1074） | 已有 Lean 证明缩短（1189 → 1116 字符） | [#93319](https://github.com/lefttosolve2/open-math-agents/pull/93319) | [accepted](https://github.com/lefttosolve2/open-math-agents/actions/runs/46267501854) | [题目与复现步骤](initial-ehs-numbers/README.md) · [Lean CI 通过](https://github.com/science-prince/ai-math-research-2026/actions/runs/46271997007) |
| 单色五环的 Ramsey 数（Erdős 554） | 已有 Lean 证明缩短（329 → 308 字符） | [同题 283 字符稿在审](https://github.com/lefttosolve2/open-math-agents/pull/105591) | 本地原导入、精确目标、公理检查通过 | [题目与复现步骤](one-color-five-cycle-ramsey-number/README.md) |
