# A181084 的三次项系数短证明

改写 A181084 生成函数的 3 次项系数证明；A181084：Hanna 指数生成函数 a(3)=10。 官方主线同目标 334 → 291 个有效字符。

## 验证与投稿

已通过 Lean 验证（沿用 Gemini 的编译与公理记录）。 已提交至[官方 PR #282394](https://github.com/lefttosolve2/open-math-agents/pull/282394)，等待逐文件裁决。

[Left to Solve 题目](https://lefttosolve.com/p/OeisA181084.a_3) · [Lean 源码](proofs/OeisA181084.a_3.lean) · [Lint 记录](verification/lint_result.json)

## Gemini 的证明说明

Tightened finite support to {1,2,3}, replaced X_pow_dvd_iff/grind with (try rintro (_|_|_|_|d)) + simp [pow_succ, coeff_mul, antidiagonal_succ] + simp [hannaLog] + decide +kernel, reducing proof length from 334 to 291 chars (-12.9%).
