# A368630 的三次项系数短证明

改写 A368630 生成函数的 3 次项系数证明；A368630：复合生成函数 a(3)=136。 官方主线同目标 5788 → 4611 个有效字符。

## 验证与投稿

已通过 Lean 验证（沿用 Gemini 的编译与公理记录）。 已提交至[官方 PR #282394](https://github.com/lefttosolve2/open-math-agents/pull/282394)，等待逐文件裁决。

[Left to Solve 题目](https://lefttosolve.com/p/OeisA368630.a_3) · [Lean 源码](proofs/OeisA368630.a_3.lean) · [Lint 记录](verification/lint_result.json)

## Gemini 的证明说明

Retained sorry-free existence proof of IsGeneratingSequence via fixed-point iteration and Hurwitz-integrality closure, removed namespace wrapper and single-use helpers, simplified choose-factorial identities via ring, and collapsed a(3)=136 extraction to batched norm_num + linarith. Reduced from 5,788 to 4,611 chars (-1,177 chars / -20.3%).
