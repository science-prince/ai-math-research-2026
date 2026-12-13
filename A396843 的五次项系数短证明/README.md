# A396843 的五次项系数短证明

改写 A396843 生成函数的 5 次项系数证明；A396843：复合生成函数 a(5)=975。 官方主线同目标 3960 → 3610 个有效字符。

## 验证与投稿

已通过 Lean 验证（沿用 Gemini 的编译与公理记录）。 同题已有更短的在审稿 [#224595](https://github.com/lefttosolve2/open-math-agents/pull/224595)（3382 字符），个人仓留档。

[Left to Solve 题目](https://lefttosolve.com/p/OeisA396843.a_5) · [Lean 源码](proofs/OeisA396843.a_5.lean) · [Lint 记录](verification/lint_result.json)

## Gemini 的证明说明

Kept sorry-free construction of SourceEquation and uniqueness mod X^(k+2), specialized K directly to u a, u b, paired constantCoeff=0 and coeff 1=1 across helper lemmas, simplified induction via mul_left_cancel₀ + linear_combination, removed namespace wrapper and pruned unused simp lemmas. Reduced from 3,960 to 3,610 chars (-350 chars / -8.8%).
