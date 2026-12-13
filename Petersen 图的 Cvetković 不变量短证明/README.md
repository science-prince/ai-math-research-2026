# Petersen 图的 Cvetković 不变量短证明

缩短 Petersen 图 Cvetković 不变量的 Lean 计算。 官方主线同目标 1105 → 907 个有效字符。

## 验证与投稿

已通过 Lean 验证（沿用 Gemini 的编译与公理记录）。 已提交至[官方 PR #282394](https://github.com/lefttosolve2/open-math-agents/pull/282394)，等待逐文件裁决。

[Left to Solve 题目](https://lefttosolve.com/p/WrittenOnTheWallII.Test.petersen_cvetkovic) · [Lean 源码](proofs/WrittenOnTheWallII.Test.petersen_cvetkovic.lean) · [Lint 记录](verification/lint_result.json)

## Gemini 的证明说明

Removed set_option maxHeartbeats and maxRecDepth, replaced the 10-element explicit Multiset literal and roots_multiset_prod_X_sub_C step with direct root extraction from (X - C 1)^5 * (X + C 2)^4 * (X - C 3), opened Multiset, and inlined intermediate matrix steps. Reduced from 1,105 to 907 chars (-198 chars / -17.9%).
