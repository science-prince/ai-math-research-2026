# A396843 的四次项系数短证明

改写 A396843 生成函数的 4 次项系数证明；A396843：复合生成函数 a(4)=117。 官方主线同目标 3952 → 3321 个有效字符。

## 验证与投稿

已通过 Lean 验证（沿用 Gemini 的编译与公理记录）。 批次已准备，官方投稿尚待确认。

[Left to Solve 题目](https://lefttosolve.com/p/OeisA396843.a_4) · [Lean 源码](proofs/OeisA396843.a_4.lean) · [Lint 记录](verification/lint_result.json)

## Gemini 的证明说明

Retained sorry-free existence proof of SourceEquation series, dropped namespace wrapper and uniqueness induction lemma U, and directly extracted coeff n (X^2) for n=3,4,5 using coeff_subst' restricted to {1,2}, solving for a(4)=117 via simp/norm_num/nlinarith. Reduced from 3,952 to 3,321 chars (-631 chars / -16.0%).
