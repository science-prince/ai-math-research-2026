# A181078 的四次项系数短证明

改写 A181078 生成函数的 4 次项系数证明；A181078：Hanna 指数生成函数 a(4)=29。 官方主线同目标 348 → 295 个有效字符。

## 验证与投稿

已通过 Lean 验证（沿用 Gemini 的编译与公理记录）。 已提交至[官方 PR #282394](https://github.com/lefttosolve2/open-math-agents/pull/282394)，等待逐文件裁决。

[Left to Solve 题目](https://lefttosolve.com/p/OeisA181078.a_4) · [Lean 源码](proofs/OeisA181078.a_4.lean) · [Lint 记录](verification/lint_result.json)

## Gemini 的证明说明

Tightened support to {1,2,3,4}, unfolded via erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset (s := {1,2,3,4})], chained rintro (_|_|_|_|_|d) with simp [pow_succ, coeff_mul, antidiagonal_succ] <;> simp [hannaLog] and closed with decide +kernel. Reduced from 348 to 295 chars (-15.2%).
