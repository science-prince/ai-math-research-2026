# Prime divisors of the imaginary factorial product (OEIS A105751)

**2026-12-01 发布更新。** 精确素因子命题的 1090 字符短证。 已提交至[上游 PR #170672](https://github.com/lefttosolve2/open-math-agents/pull/170672)，待官方验收。

精确目标 / Exact target: `OeisA105751.prime_divides_some_term`.

For every natural prime `p`, there is an index `n` such that `a n ≠ 0` and
`(p : ℤ) ∣ a n`, where `a n` is the integer floor of the imaginary part of
`∏ k ∈ Finset.range (n+1), (1 + k*i)`.

This task concerns a shorter proof of a known result. It does not solve either
of the asymptotic valuation conjectures in the same source file. The site API
classifies the target as `known`; the pinned local catalogue calls it `warmup`.
The user subsequently explicitly fixed this exact target as this worker's only
authorized problem. Both classifications are preserved rather than concealed.

## Mathematical argument

Write `g k = 1 + k*i` in the Gaussian integers and `z = ∏ k < p, g k`.
The map to the complex numbers preserves products, and the imaginary
coordinate is an integer, so the floor in the official definition disappears.
For odd `p = 2m+1`, pair `g(k+1)` with `g(p-k-1)`. Each paired factor has
imaginary coordinate `p`, and divisibility of imaginary coordinates is
preserved by multiplication. Hence `p ∣ z.im`.

If `z.im` is nonzero, use index `p-1`. Otherwise every `g k` is nonzero, so
`z` is nonzero and its real coordinate is nonzero. Multiplying by `g p` gives
imaginary coordinate `p*z.re`, so index `p` works. For `p=2`, use `a 4=-40`.

The original proof is credited to eitanteperman; the published Gaussian
integer pairing approach is credited to B221393. The proposed revision
simplifies the floor/cast bridge and the presentation of the nonzero witness.
It is not a new mathematical theorem or a claim of first formalization.

## Verification status

Local exact-target verification passed at 2026-12-01T15:51:35+08:00 with the original
import and the root-qualified target guard. The final file has 1090 effective
characters compared with 1167 on the fixed upstream main snapshot.
The transitive axioms are exactly `Classical.choice, Quot.sound, propext`.

Proof SHA256: `f6ce28fb7b04d7964b668b922be4f89971bad74d1ab59a6810bdb31fbb92894f`.
The first failed attempt remains locally archived; it is not treated as a valid
proof or as a passed audit. The public evidence contains the final passing run.
`verification/` records local validation; `publication/` records actual remote
receipts separately. The standalone `reproduce.sh` procedure has not been run
from a fresh dependency download in this task.

The environment is Lean 4.33.1, Formal Conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. Only `propext`,
`Classical.choice`, and `Quot.sound` are permitted in the final proof.

## Publication scope

At the user's explicit direction, this delivery is to
`science-prince/ai-math-research-2026` only. An upstream PR or upstream CI
result is not required. Two attempted pushes to the upstream fork failed
with GitHub's `fatal error in commit_refs_rules`. At the initial closeout, no upstream branch or PR
receipt was obtained. Those failed attempts do not affect the local proof.
No further upstream writes will be attempted as part of this task.

## Provenance

- Problem: https://lefttosolve.com/p/OeisA105751.prime_divides_some_term
- Sequence: https://oeis.org/A105751
- Original target: `original-statement.lean` (unaltered pinned source).
- Current main comparison: `comparison/`, with its exact commit and blob.
- Personal-repository publication receipts are recorded locally after the write
  and remote source readback. This archived commit cannot contain its own SHA.

中文说明：这是已有结论的短证明工作。整除性来自高斯整数因子的配对；
非零性通过在相邻的 `p-1`、`p` 两项中选择得到。不得把候选文字长度、
本地编译、官方 accepted 或合并状态互相替代。
