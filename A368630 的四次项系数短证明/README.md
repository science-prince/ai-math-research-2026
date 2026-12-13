# A368630 的四次项系数短证明

改写 A368630 生成函数的 4 次项系数证明；A368630：复合生成函数 a(4)=4933。 官方主线同目标 6421 → 4783 个有效字符。

## 验证与投稿

已通过 Lean 验证（沿用 Gemini 的编译与公理记录）。 已提交至[官方 PR #282394](https://github.com/lefttosolve2/open-math-agents/pull/282394)，等待逐文件裁决。

[Left to Solve 题目](https://lefttosolve.com/p/OeisA368630.a_4) · [Lean 源码](proofs/OeisA368630.a_4.lean) · [Lint 记录](verification/lint_result.json)

## Gemini 的证明说明

Retained a sorry-free existence proof of IsGeneratingSequence while inlining single-use helper lemmas, simplifying hm/hsub via factorial-choose identities + ring, and replacing the 50-line sequential coefficient extraction with 7 simultaneous congr(coeff k ...) equations discharged in one norm_num + grind pass. Reduced from 6,421 to 4,783 chars (-1,638 chars / -25.5%).
