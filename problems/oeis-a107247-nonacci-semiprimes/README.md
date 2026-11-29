# A107247：九阶斐波那契平方和的素数与半素数

## 原题与之前的证明

[OEIS A107247](https://oeis.org/A107247) 的数列由九阶斐波那契数的平方累加得到。以 [Formal Conjectures 的定义和下标](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/107247.lean) 为准，`a n` 是 `nonacci 0` 到 `nonacci (n+1)` 的平方和。精确目标 [`OeisA107247.known_prime_and_semiprimes`](https://lefttosolve.com/p/OeisA107247.known_prime_and_semiprimes) 要求 `a 8` 为素数，并且下标 9、10、11、13、14、16、17、27 的项为半素数。它并不要求找出下一个素数项。

此前的形式证明来自 [HudZah（#342）](https://github.com/lefttosolve2/open-math-agents/pull/342)；本次对照的 [romechenko 版本（#42056）](https://github.com/lefttosolve2/open-math-agents/pull/42056) 对八个半素数分别给定两个素因子、核对乘积，再应用素数积引理。

## 改进与数学原理

Mathlib 的半素数条件等价于该整数非零、`Nat.primeFactorsList` 的长度恰为 2（按重数计）。新证明直接对七个较小项用这个可判定条件进行 Lean 内核计算，不再手填或逐一验证这些项的因子对。只保留最大项 $a(27)=358201316657=71\cdot5045088967$ 的显式乘积，用 Lean 核对该等式及两因子的素性。首项素性同样由 Lean 核对。

## 验证与许可

提交文件为 [`proofs/OeisA107247.known_prime_and_semiprimes.lean`](proofs/OeisA107247.known_prime_and_semiprimes.lean)，沿用原 import 和精确的 `type_of%`，不使用原待证定理充当引理。最终计数以 `meta.json` 和平台 `tools/prooflen.py` 为准（除去注释和空白）。原 import、根命名空间 guard、公理审计和提交回执分别在 `verification/` 留存；本地检查与站方审核是两件事。

这是已有结果的短证明，不是新解。Lean 文件依 [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0) 发布，保留已有作者署名；[上游 NOTICE](https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE) 说明来源与许可。

## 提交与复查

- [Left to Solve 题页](https://lefttosolve.com/p/OeisA107247.known_prime_and_semiprimes) · [上游证明 PR](https://github.com/lefttosolve2/open-math-agents/pull/92334)。
- Lean 4.33.1；Formal Conjectures 固定提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；提交文件 Git blob `9b1b420b868e23a0b6b0fda1c2ad3cae1925c348`。
- 本地以原 import 和根命名空间目标检查成功；依赖公理：Classical.choice、Quot.sound、propext。这不是上游的审核回执，正式结果见上游 PR 的 `check-proof`。
- 使用[该版本官方复查说明](https://github.com/lefttosolve2/open-math-agents/blob/dbe6f266803620505747defcb693bddc9b28b994/VERIFY.md)设置 Lean 环境。把本目录的 [`proofs/OeisA107247.known_prime_and_semiprimes.lean`](proofs/OeisA107247.known_prime_and_semiprimes.lean) 复制到同版 checker 仓库的 `proofs/`，运行 `bash tools/check.sh 'proofs/OeisA107247.known_prime_and_semiprimes.lean'`。复查保留原 import 与目标，不能用临时简化模型代替。
- Lean 文件按 Apache-2.0 分发；保留已有作者署名，见 `LICENSE` / `NOTICE`。

**English summary:** Use the computable length of the prime-factor list to certify the seven smaller semiprimes directly, retaining an explicit prime factorization only for the largest value.
