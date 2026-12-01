# Giuga three-prime-factor classification / Giuga 三素因子分类

For ordered primes `p < q < r`, the three conditions

\[
p\mid qr-1,\qquad q\mid pr-1,\qquad r\mid pq-1
\]

hold **if and only if** `(p,q,r)=(2,3,5)`. Consequently the product is 30.
The proof treats all natural primes, with no search cutoff.

对于三个递增的不同素数，上述 Giuga 局部整除条件恰好刻画 `(2,3,5)`。
这是已知初等结果的独立 Lean 形式化；不主张新数学发现、不主张数学或形式化首创。
本成果是一个完整独立分类，辅助的乘积推论不另计成果。

## Exact scope and source

- Source platform API: <https://lefttosolve.com/api/problems/AgohGiuga.agoh_giuga.variants._1000_le_digits_length_of_isStrongGiuga>
- Source problem ID: `AgohGiuga.agoh_giuga.variants._1000_le_digits_length_of_isStrongGiuga`.
- Source pool: platform `kind=known` (the “not yet in Lean” pool label). The live source already records a solution; this work does not claim that root target is newly solved.
- Source FC pin: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Independent subproblem ID: `giuga-three-distinct-prime-factor-divisibility-classification`.
- Exact theorem: `_root_.AgohGiuga.ThreePrimeFactors.classification`.
- Exact import: `Mathlib`. This standalone subtheorem is intentionally independent of the placeholder-bearing Formal Conjectures module. The original module/target are preserved in `sources/AgohGiuga.lean.txt` and `sources/source-problem.json`.

The source module explains the weak Giuga criterion `p | n/p - 1` for each prime
factor. For a product of three distinct primes, these are exactly the three
divisibilities classified here. This is useful as the complete three-factor case
in candidate classification and counterexample searches. It permits 30, so it is
a classification of the weak local conditions rather than an existence result for
a strong Giuga counterexample.

**Neither the 1000-digit bound nor the original Agoh–Giuga conjecture is proved by
this work.** No theorem is asserted here about all numbers with four or more
prime factors. The equivalence between the power-sum definition and the local
criterion is background from the source, not a theorem proved or imported by this
artifact. The Lean theorem itself assumes precisely the displayed local conditions.

## Proof

Set `S = pq + pr + qr - 1`. Each of the three primes divides `S`; pairwise
coprimality implies `pqr | S`. Since `S > 0`, we have `pqr <= S`.
If `p >= 3`, then `pqr >= 3qr > S`, impossible. Thus `p=2`.
If `q >= 4`, then `qr >= 4r`, but `2qr <= 2q+2r+qr-1` and `q<r` imply
`qr<4r`. Thus `q=3`. Finally `6r <= 6+5r-1` gives `r<=5`, and primality
with `r>3` gives `r=5`. The reverse direction is checked by exact arithmetic.

证明以整除与大小界完成全称分类，不依赖有限数值测试。独立推导先记录在
`INDEPENDENT-DERIVATION.md`，之后才读取现有证明正文进行比较。

## Verification and reproduction

Lean: `leanprover/lean4:v4.33.1`; Mathlib:
`0df444a360eaa60ab8c11dca51a86af692955474` (`v4.33.1`).

`proofs/Proof.lean` includes the exact expanded statement checked against the
fully qualified root theorem and prints the transitive axioms of both exported
theorems. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted.

On a fresh Linux checkout with Elan:

```bash
cd problems/giuga-three-prime-factor-classification
lake exe cache get
bash scripts/verify.sh
```

The lockfile is committed. GitHub Actions runs the same script and preserves its
raw log. `SHA256SUMS` binds the portable project to the verified proof bytes.
Local Windows validation uses `verify_local.py`, the configured Anaconda
`selfcontrol` interpreter, read-only shared dependency objects, and the mandatory
`Local\AI4MATHSmallProblemsLeanCompiler` mutex. It preserves rejected attempts as
well as the accepted log. These archived failures are not counted as proofs.

## Attribution and publication

The mathematical criterion and its historical context are credited to the
Formal Conjectures authors and the Giuga literature cited by their source module.
The present elementary argument and Lean implementation were independently
developed in this task by WZMStudio with an AI assistant. No third-party proof
body was copied. This artifact uses Apache-2.0; see `LICENSE` and `NOTICE`.

Publication scope is exclusively the personal research repository
`science-prince/ai-math-research-2026`. No official Left to Solve PR or official CI
is requested or required. Current evidence is recorded in `verification/` and
`publication/`; comparison limitations are recorded in `COMPARISON.md`.
