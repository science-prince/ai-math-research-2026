# Left to Solve #18: a bounded-or-exponential collision dichotomy

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#242](https://github.com/science-prince/ai-math-research-2026/pull/242) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Deeper with independent root replay.

For the fixed original orbit from 2, the registered H2 has an equivalent exact sparse-depth integer test. Any persistent low-bit bias of the odd-return orbit gives an exponential collision penalty at large resolutions, and H2 is equivalent to uniformity at every fixed return modulus. A paper application of Evertse–Ferretti gives at least order log K log log K even terms; the sharp covering comparison is only over varying genuine seed pairs. No inequality decides which side of the dichotomy the fixed seed lies on. Root independently rebuilt and kernel-checked 25 strict Lean 4.33.1 Init modules, 214 named standard-only-or-fewer checks and exact control scripts. The equivalent forms are verified in the integer model, not an end-to-end OMA proof; H2 and the odd-density conjecture remain open. This pack supersedes both unsubmitted earlier drafts.

Outer SHA-256: `ff7518ca6f9037839563b21f4da619150ea75f78a896364416d6667803de6123`. Inner SHA-256: `28d635cf1413125fd3a48798116f3d43c4fea7232390369ccb265be5b67d37b7`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` and `bash replay.sh` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
