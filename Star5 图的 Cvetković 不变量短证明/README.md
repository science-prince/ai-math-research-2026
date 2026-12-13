# Star5 图的 Cvetković 不变量短证明

缩短 Star5 图 Cvetković 不变量等于 5 的 Lean 证明。 官方主线同目标 1004 → 819 个有效字符。

## 验证与投稿

已通过 Lean 验证（沿用 Gemini 的编译与公理记录）。 同题已有更短的在审稿 [#160179](https://github.com/lefttosolve2/open-math-agents/pull/160179)（789 字符），个人仓留档。

[Left to Solve 题目](https://lefttosolve.com/p/WrittenOnTheWallII.Test.Star5_cvetkovic) · [Lean 源码](proofs/WrittenOnTheWallII.Test.Star5_cvetkovic.lean) · [Lint 记录](verification/lint_result.json)

## Gemini 的证明说明

Inlined rank-2 matrix factorization Star5.adjMatrix ℝ = A * B, 2x2 product B * A = !![0,5;1,0], and X^2 - C 5 = (X - C √5)*(X + C √5) into a single charpoly identity, opened Multiset to drop prefixes, and removed redundant arguments from final simp. Reduced from 1,004 to 819 chars (-185 chars / -18.4%).
