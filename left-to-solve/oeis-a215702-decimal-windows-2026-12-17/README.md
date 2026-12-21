# OEIS A215702: simultaneous prime-free decimal windows

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#270](https://github.com/science-prince/ai-math-research-2026/pull/270) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Wider with independent root replay.

Constructs prime-free windows for b^4096+1 around arbitrarily many consecutive decimal cutoffs with repeated index period and an explicit three-window witness of width 513 bases per window. Independent strict Lean replay checked eight Init modules and 48 named axiom audits; the C++ and CRT checks worked for 771 moduli. The larger frequency bound is paper-only and these prime-free windows do not settle the asymptotic constant.

Outer SHA-256: `167e3cc4e5f299325f66e85dce7bc1f77f33a12b95ed4a168a2fe5dae3fb0812`. Inner SHA-256: `404147e405343813edb8935bd8590f41979b30c90b3828fcc377e7ce10bee3e5`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` and `bash replay.sh` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
