# A183129 的三次项系数短证明

改写 A183129 生成函数的 3 次项系数证明；A183129：Hanna 指数生成函数 a(3)=5。 官方主线同目标 378 → 291 个有效字符。

## 验证与投稿

已通过 Lean 验证（沿用 Gemini 的编译与公理记录）。 已提交至[官方 PR #282394](https://github.com/lefttosolve2/open-math-agents/pull/282394)，等待逐文件裁决。

[Left to Solve 题目](https://lefttosolve.com/p/OeisA183129.a_3) · [Lean 源码](proofs/OeisA183129.a_3.lean) · [Lint 记录](verification/lint_result.json)

## Gemini 的证明说明

Rewrote with erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset (s := {1,2,3})], split support with (try rintro (_|_|_|_|d)), expanded products with simp [pow_succ, coeff_mul, antidiagonal_succ] <;> simp [hannaLog], and closed with decide +kernel. Reduced from 378 to 291 chars (-23.0%).
