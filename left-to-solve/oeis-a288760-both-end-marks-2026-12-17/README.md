# OEIS A288760: exact quotient intersection and union of large marks

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#273](https://github.com/science-prince/ai-math-research-2026/pull/273) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Deeper with independent root replay.

Among distinct sixth-step quotient outputs, Lean exactly proves double-marked 25,422,148 and marked-at-either-end 129,780,146. Source hashes match the independently replayed 520 prerequisites, and all 149 additional modules independently pass strict compilation and leanchecker. Independent C++ reproduced all 31,343 residual ratio classes and the total. Including zero, the quotient total is 129,780,147 plus the positive neutral quotient count; 42,326,483 for that complement is a target only. Numerator marks may overlap the additive witnesses, so never add this union to the existing lower bound. Not a stock OMA verdict or a complete proof.

Outer SHA-256: `ebabf26b13ea3b36a28d1dfe300ab9d7789252643841cacdb608c89734e20932`. Inner SHA-256: `9228b4231edcf57ceef048faedfeb147bc4a34c71b5b2f61ef85cce8c4b05c04`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` then run `sh batch.sh $(cat allfiles.txt)` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
