# 房形图的 Cvetković 不变量短证明

缩短房形图 Cvetković 不变量的 Lean 计算。 官方主线同目标 1562 → 988 个有效字符。

## 验证与投稿

已通过 Lean 验证（沿用 Gemini 的编译与公理记录）。 已提交至[官方 PR #282394](https://github.com/lefttosolve2/open-math-agents/pull/282394)，等待逐文件裁决。

[Left to Solve 题目](https://lefttosolve.com/p/WrittenOnTheWallII.Test.house_cvetkovic) · [Lean 源码](proofs/WrittenOnTheWallII.Test.house_cvetkovic.lean) · [Lint 记录](verification/lint_result.json)

## Gemini 的证明说明

Dropped set_option maxHeartbeats 1000000 and explicit 5x5 matrix construction, computed charpoly directly via det_succ_row_zero + ring, unified three IVT root localizations into a single intermediate_value_uIcc helper, and identified the 5 distinct roots as a list closed by simp + grind. Reduced from 1,562 to 988 chars (-574 chars / -36.7%).
