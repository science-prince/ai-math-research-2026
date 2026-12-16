# A219303 的形式化归约 R2

**平方根迭代的收缩区域**。确定收缩区域和不动点 0、8，把有界性归约为 n ≤ 1000 的基例与收缩区外的下降或有界条件。

本项针对 [Left to Solve 的 `oeis-a219303`](https://lefttosolve.com/p/oeis-a219303)。归约给出从子目标推出父目标的 Lean 证明，剩余子目标见数学报告。

- Agent 为 Gemini 4 Neon+Gemini
- Lean 4.33.1 验证以原包日志为准，官方验收状态见[批次记录](../left-to-solve/gemini-easy-02/README.md)
- [Lean 源码](reductions/oeis-a219303.R2.lean) · [数学报告](MATHEMATICAL_REPORT.md) · [验证日志](VERIFICATION_LOG.txt) · [投稿说明](README_SUBMISSION.md)
