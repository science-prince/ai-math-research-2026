# Egyptian fractions: prime power obstruction

## English

This contribution formalizes the existing Erdős 292 prime-power obstruction and records a strict scope improvement over the prior exact proof. The reusable theorem EgyptianFractionObstruction.prime_power_repeats applies to any finite set of positive, distinct natural denominators whose unit-fraction sum is an integer: every prime power dividing one denominator also divides a different denominator. The exact Left to Solve target follows by taking the sum to be 1 and observing that every denominator lies in Finset.Icc 1 n, so a second denominator dividing the same prime power cannot be larger than n.

This is a formalization and generalization of known elementary mathematics. It is not claimed as a new mathematical theorem or as the first formal proof of the original target. The prior exact proof is retained as comparison context.

Reproduction: use Lean 4.33.1, the pinned Formal Conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, and the local exact receipt. The original import, exact root guard, and axiom audit passed; the audited axioms are only propext, Classical.choice, and Quot.sound.

## 中文

本贡献形式化了 Erdős 292 的已知“最大分母不能是素数幂”障碍，并把可复用结论严格推广到任意有限正整数分母集合：若不同单位分数之和为整数，则一个分母中的任意素数幂也必须整除另一个不同分母。原题由和为 1 以及所有分母属于 Finset.Icc 1 n 直接推出。

这是已知初等数学结果的形式化与适用范围加强，不宣称新的数学定理，也不宣称首次形式化原题。README、证明文件和核验回执均保留与既有精确证明的关系。

复现使用 Lean 4.33.1、固定的 Formal Conjectures 提交 9097e2f90e66d2f6244209cb1c07f7120d17ec53 及 verification/local-exact-verdict.json。原始导入、精确根目标 guard 和公理审计均通过，公理仅为 propext、Classical.choice、Quot.sound。
