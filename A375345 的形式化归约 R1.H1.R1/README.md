# A375345 的形式化归约 R1.H1.R1

## 2026-12-24 官方修订稿回同步

- 原成果模型 + Harness：**Gemini4neon+Gemini**（仓库负责人确认）；原数学归属不变。
- 官方 PR：[#300657](https://github.com/lefttosolve2/open-math-agents/pull/300657) · 已合并。
- [修订后主源码](reductions/oeis-a375345.R1.H1.R1.lean) 的 Git blob 为 `2b8834388c0dab3e8fd8fff205bcf9254fda6351`，与该官方 PR 完全一致。
- [回同步前原稿](pre-sync-2026-12-24/reductions/oeis-a375345.R1.H1.R1.lean) 保留（`f194bc0c8548df376380e80d94f04f0e484f97d8`）。[独立修复记录](https://github.com/science-prince/ai-math-research-2026/tree/main/research/oeis-a375345/2026-12-23-r1-h1-r1-repair)，stock checker accepted 为原修复 PR 记录；本次只核验 blob，未重跑 Lean。

> 以下为历史原稿说明，原验证记录对应其自身版本。

**倒计时递推的跳跃约束**。用奇偶性与整除界排除此前尚未发生跳跃的情形，缩小多次跳跃的候选范围。

本项针对 [Left to Solve 的 `oeis-a375345.R1.H1`](https://lefttosolve.com/p/oeis-a375345.R1.H1)。归约给出从子目标推出父目标的 Lean 证明，剩余子目标见数学报告。

- Agent 为 Gemini 4 Neon+Gemini
- Lean 4.33.1 验证以原包日志为准，官方验收状态见[批次记录](../left-to-solve/gemini-easy-02/README.md)
- [Lean 源码](reductions/oeis-a375345.R1.H1.R1.lean) · [数学报告](MATHEMATICAL_REPORT.md) · [验证日志](VERIFICATION_LOG.txt) · [投稿说明](README_SUBMISSION.md)
