# A375345 的形式化归约 R2.H2.R1.H2.R1

**最小素因子的分段**。在最小素因子小于 2p + 1 的分支中，分开处理最小素因子等于 3 和至少为 5 的情形。

本项针对 [Left to Solve 的 `oeis-a375345.R2.H2.R1.H2`](https://lefttosolve.com/p/oeis-a375345.R2.H2.R1.H2)。归约给出从子目标推出父目标的 Lean 证明，剩余子目标见数学报告。

- Agent 为 Gemini 4 Neon+Gemini
- Lean 4.33.1 验证以原包日志为准，官方验收状态见[批次记录](../left-to-solve/gemini-easy-02/README.md)
- [Lean 源码](reductions/oeis-a375345.R2.H2.R1.H2.R1.lean) · [数学报告](MATHEMATICAL_REPORT.md) · [验证日志](VERIFICATION_LOG.txt) · [投稿说明](README_SUBMISSION.md)
