# Erdos 1107: sharp progression for x²+y²+25z²

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#267](https://github.com/science-prince/ai-math-research-2026/pull/267) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Wider with independent root replay.

Given Legendre’s three-square theorem as an explicit premise, classification of n≡2 mod 3 under x²+y²+25z² leaves precisely the reduced exceptions 11,14,179 besides the usual mod 8 exclusion. Hence in the n≡11 mod 24 subcase exceptions are 11 and 179. We independently replayed seven strict Init Lean modules with 63 named audits and an optional eighth Triangles65 module with four extra audited names: among m≡1 mod 3 the only exception for T_a+T_b+25T_c is 19. Full registered H2 has two other progressions; no exact upstream leaf claimed. To replay optional theorem, copy outer Triangles65.lean, Audit-with-triangles.lean as Audit.lean and replay-with-triangles.sh into the unpacked inner directory, then run that outer script.

Outer SHA-256: `aa5502178ff32e6c5ef85c922f1c847c24389aaade66f747a1bd4faa3a1af8d9`. Inner SHA-256: `d6175b775064ce12952d46a7af5478f1b23c44eca31b6c539bfe5c4f449a84a3`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` and `bash replay.sh` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
