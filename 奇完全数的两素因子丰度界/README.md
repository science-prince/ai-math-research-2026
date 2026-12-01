# 奇完全数的两素因子丰度界

For odd primes `p,q` and arbitrary natural exponents `a,b`, this package proves

\[
8\sigma(p^a q^b)<15p^a q^b,
\qquad \sigma(n)=\sum_{d\mid n}d.
\]

It also proves `¬ Nat.Perfect (p^a*q^b)`. Equal primes and zero exponents are included.
这是经典数论结果的独立 Lean 形式化和证明简化；**没有解决奇完全数猜想**，也不声称首次形式化“两素因子排除”。

## Contribution and limits / 贡献与边界

The exact independently selected subtheorem is
`PerfectNumbers.TwoPrimeFactors.abundancy_bound`. Its parent is the site's
`PerfectNumbers.odd_perfect_number_conjecture`, in the `find a proof` / `open` pool.
The saved live source response reports `solution: null`; the original statement is
`∀ n, Nat.Perfect n → Even n`. We retain the original import
`FormalConjectures.Wikipedia.PerfectNumbers` and explicitly verify its root type.
We do **not** inhabit that parent theorem or use its unproved body.

The uniform bound gives a quantitative deficiency margin for every number of the
displayed form, not merely a finite computation. Since a positive perfect number
satisfies `σ(n)=2n`, it immediately excludes this entire family.

Our proof uses a direct natural-number induction:
for `1≤c≤p`, `(c-1)∑ᵢ₌₀ᵃpⁱ < c pᵃ`.
For distinct odd primes, one is at least 3 and the other at least 5, so the two
bounds multiply to `8σ<15n`. For equal primes, combine the exponents and use the
stronger single-base estimate `2σ<3n`. No rational casts or prime factorization
decomposition are needed in this proof.

证明思路：先在自然数中归纳得到 `(c-1)(1+p+⋯+p^a)<cp^a`，其中
`1≤c≤p`。两个不同奇素数中，一个至少为 3，另一个至少为 5；分别取
`c=3,5`，再用互素数的因数和乘法性即得 `8σ(n)<15n`。
两个素数相同时，将指数合并，使用更强的单素数幂界。完全数满足
`σ(n)=2n`，与上述严格界矛盾。这个结论是整个无穷参数族的证明，
不依赖有限枚举；但它只是原问题的经典局部排除，不能称为原猜想的解。

The upstream proof credited to **@sukhman31** already excludes odd perfect
numbers with at most two distinct prime factors. The proof credited to **@ivillar**
already gives the more general, prime-dependent rational estimate
`σ(p^a)/p^a < p/(p-1)`, and extends it to arbitrary factor sets. Those existing
results must not be confused with a new discovery here: the prime-dependent bound
is often sharper than our fixed `15/8` bound.

`Baseline.lean` retains only @sukhman31's two verbatim prime-power helpers from
the retrieved current-main two-prime proof, their necessary adapter to the chosen
numerical target, and precisely the same remaining target code as `Proof.lean`.
All unrelated factor-count branches and stronger unused
results are excluded. The reproducible comparison is in
`verification/comparison.json`; both routes have separate exact Lean audits.
The comparison is against this explicit adapted baseline, not a claim about the
shortest possible proof or a percentage reduction of the whole upstream file.

## Reproduction / 复现

Pinned dependencies: Lean **4.33.1**; formal-conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`; mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.
The package root contains the full matching `lake-manifest.json`.
`verification/dependencies.json` compares every declared dependency with the
actual read-only local checkout used for verification.

On a fresh Linux checkout with Elan installed:

```sh
cd '奇完全数的两素因子丰度界'
lake exe cache get
lake build .lake/packages/formal_conjectures/FormalConjectures/Wikipedia/PerfectNumbers.lean
bash scripts/verify.sh
```

The dedicated personal-repository workflow performs this pinned build and runs
both exact target and axiom checks. Its result is recorded separately from the
local verdict; no unobserved CI success is claimed.

On the original Windows research workspace, run `verify_local.py` with
`D:/Anaconda3/envs/selfcontrol/python.exe`; use `--baseline` for the comparison
route. This local script intentionally depends on the original workspace layout
and calls `_manager/lean_runner.py` with the public compilation mutex
`Local\AI4MATHSmallProblemsLeanCompiler`. It writes all compiled overlays locally;
the shared packages and pinned formal-conjectures checkout remain read-only.
Do not directly execute heavy Lean/Lake commands on that shared host.

The local logs retain the initially rejected draft and the successful final
candidate separately. `verification/local-verdict.json` and
`verification/baseline-verdict.json` bind successful checks to exact SHA256 hashes.
Both expanded targets are checked using `_root_` references. Transitive axioms are
restricted to `propext`, `Classical.choice`, and `Quot.sound`.

## Provenance and publication / 来源与发布

The independent proof plan predates reading existing proof bodies and is retained
in `attempts/independent-plan.txt`. The selected source status, original statement,
pinned comparison sources, related PR metadata, collection failures, and comparison
metrics are retained under `source/` and `verification/`.

The current candidate passed its complete local audit. The final same-target
comparison and its separately checked baseline hashes are recorded in
`verification/comparison.json` and `verification/baseline-verdict.json`.
The metric includes all called helpers and excludes the identical corollary.
An earlier rational baseline also passed and is retained under `attempts/`
as a secondary comparison; both percentages are explicitly reported below.
The checked candidate SHA256 is
`21ae307e4549b85a8e36db0905d4ab9a9b93a580f586e187509680523d79a5c6`.

Current-main retrieval and scoped PR coverage are documented in `source/COMPARISON.md`.
Network errors are not evidence that no other proof exists. In particular, no
first-formalization, exhaustive novelty, or global shortest-proof claim is made.

Publication is restricted to `science-prince/ai-math-research-2026`, in the root
directory named after this problem. **No official PR is required or submitted.**
Only a verified personal publication with byte-identical proof source is countable.
The local publication receipt records the actual branch, commit, PR, and CI status.

Licensing and attribution: Apache-2.0; see `NOTICE` and `LICENSE`.

Both primary routes passed exact local Lean audits. For the identical quantitative target, the current-main adapted baseline has **2174** significant Unicode code points and the independent candidate has **1293**: **881 fewer (40.52%)**. Only called helper closures are counted. This is a specific adapted-baseline comparison, not a global shortest-proof claim.
The separately verified rational route has 2149 code points (39.83% reduction to the candidate); it is slightly smaller than the current-main adapted natural-number route. Both comparisons are reported, and no claim that the current-main adapter is optimal is made.
