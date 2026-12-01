# Brown 方程的因子分解判据与二进赋值障碍

## Scope / 范围

This directory publishes an independently formalized structural result for the Brown–Brocard factorial equation

[ n! + 1 = m^2. ]

它对应 Formal Conjectures 中的 `Erdos398.erdos_398`，原始导入为 `FormalConjectures.ErdosProblems.«398»`。这里发布的是经典初等结构的独立 Lean 形式化，不主张数学首创、首次形式化或解决 Erdős 398。它也不涉及另一类关于素数间隙的 Brocard 题目。

For `n ≥ 4`, the formalized statements identify solutions with a finite divisor certificate for `Q = n! / 4`: complementary coprime divisors differ by one. The source also formalizes the odd unitary-divisor version, the fact that every prime-power block lies wholly in one of the two consecutive factors, and the exact two-adic split of `m - 1` and `m + 1`.

已形式化的六个独立定理为：

- `Erdos398.BrownFactorization.half_factorization`
- `Erdos398.BrownFactorization.unitary_divisor_criterion`
- `Erdos398.BrownFactorization.prime_power_block`
- `Erdos398.BrownFactorization.all_prime_power_blocks`
- `Erdos398.BrownFactorization.two_adic_split`
- `Erdos398.BrownFactorization.odd_unitary_divisor_criterion`

## Verification / 核验

The frozen local exact audit `20261201-194714` finished with exit code 0 under Lean 4.33.1. It checked the original import, the exact parent `type_of%` guard, and the explicitly expanded independent targets. The audited declarations use only `propext`, `Classical.choice`, and `Quot.sound` as transitive axioms. The accepted source contains no `sorry`, new `axiom`, or `native_decide`.

本目录只上传无条件成立的 `Proof.lean` 及核验回执和日志；没有上传未闭合的 `Reduction.lean`。本地审计中的条件归约只说明：若两个未证明的无界排除假设 H1/H2 成立，则可推出父命题；它不是父猜想的证明。

Published evidence:

- `Proof.lean` — the six theorem declarations above.
- `verification/local-exact-verdict.json` — accepted exact receipt.
- `verification/lean-20261201-194714.log` — Lean output and axiom audit.
- `verification/runner-20261201-194714.log` — mutex runner timeline and exit record.

## Limits and counting / 局限与计数

The parent conjecture remains open. In particular, for `n ≥ 8`, the two complementary odd unitary-divisor exclusions used by the conditional reduction remain unproved. This publication therefore does not solve `Erdos398.erdos_398`.

该结果属于独立的 Brown 恒等式/判据形式化，不是 registered 题目的新闭合，站点 20 项计数为 **0**；本 PR 不提交上游 Formal Conjectures。

## Frozen hashes / 冻结哈希

- `Proof.lean` SHA-256: `81ffaa5dfbd21a821f39c79965b57583178323691fe45b8473edcb6efc6f15c7`
- Local accepted combined source (`Proof` + newline + omitted conditional reduction): `5f7d2c7af67e559139cfb14d1be1e918602a7e3f3740575b05a5033682972a2f`
- Formal Conjectures pin: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`

The combined hash above is the frozen local audit manifest hash; the published proof file is verified separately by its `Proof.lean` SHA-256.

## Attribution / 归属

The imported Formal Conjectures module is used by reference and remains under its upstream license. This directory contains the independent theorem source and reproducibility evidence for the structural subresult.