# Erdős–Straus fixed-denominator divisor criterion

## 结果与范围 / Result and scope

本项目独立形式化了 Erdős 242 中的一个完整子命题：**给定首分母 x，严格递增的三项单位分数分解，等价于一个有限约数证书。**
这不是开放的 Erdős–Straus 猜想的新解，也不主张经典因子分解方法的数学首创。

源题来自 Left to Solve 的 `find a proof`：`Erdos242.erdos_242`。
源题要求对每个 n>2 找到 1≤x<y<z，使 4/n=1/x+1/y+1/z。
本结果没有证明每个 n 都存在合适的 x；原猜想仍未解决于本工作。

This project independently formalizes a complete fixed-first-denominator
criterion for the strictly ordered version of Erdős Problem 242. It uses the
classical factorization of a two-unit-fraction equation. The contribution is
the exact Lean equivalence, including integrality, positivity and strict
ordering, rather than a new solution of the open conjecture.

## 精确子命题 / Exact subtheorem

Fix natural numbers n>2 and x≥1 with n<4x. Put A=4x−n and B=nx. Then

\[
\exists y,z\in\mathbb N:\quad x<y<z,\qquad
\frac4n=\frac1x+\frac1y+\frac1z
\]

if and only if there is a natural number d satisfying all six conditions:

\[
0<d<B,\quad d\mid B^2,\quad
A\mid(B+d),\quad A\mid(B+B^2/d),\quad Ax<B+d.
\]

The reconstruction is explicit:

\[
y=(B+d)/A,\qquad z=(B+B^2/d)/A.
\]

Thus the search for the remaining denominators is finite and complete:
enumerate divisors of B² below B and apply the divisibility and ordering
conditions. It applies to every n>2, including composite n, and to every
admissible fixed x. No primality or congruence restriction is introduced.

Lean declaration: `Erdos242.FixedDenominator.divisor_criterion` in `Proof.lean`.
Its definitions are expanded independently in `Guard.lean` to check the
exact root-qualified theorem type. The imported open theorem is never used
as a proof dependency.

## 证明 / Proof

Clearing the nonzero denominators gives Ayz=B(y+z). Positivity implies
Ay>B and Az>B. Set d=Ay−B and e=Az−B; expanding yields de=B².
Strict ordering y<z gives d<e, hence d<B. The remaining certificate
conditions express that y,z are integers and x<y.

Conversely, put e=B²/d. The certificate gives de=B², e>B>d, and exact
quotients y=(B+d)/A and z=(B+e)/A. These satisfy x<y<z. Expanding de=B²
and cancelling positive A recovers Ayz=B(y+z), then the fraction identity.
The independent pre-verification derivation is retained in
`source/independent-derivation.md`.

## 验证 / Verification

The original import is `FormalConjectures.ErdosProblems.«242»`, pinned to
Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
Lean is `leanprover/lean4:v4.33.1`; the pinned dependency manifest records
Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The local original-import build and the independently expanded `_root_`
guard passed on December 1, 2026. The only transitive axioms are
`propext`, `Classical.choice`, and `Quot.sound`. Raw logs, the exact audit
source, the runner timing, and the accepted verdict are in `verification/`.
The proof SHA256 is recorded in `proof.sha256` and the verdict.

There is one independent result. Auxiliary private lemmas are not counted
separately. A Lean proof is not an experimental or general-conjecture result.

## 复现 / Reproduction

On a fresh machine with the pinned Lean toolchain:

```sh
lake update
lake exe cache get
lake build .lake/packages/formal_conjectures/FormalConjectures/ErdosProblems/242.lean
bash scripts/verify.sh
```

`scripts/verify.sh` verifies the published proof hash, concatenates the proof
with its expanded guard, runs Lean, and checks the complete printed axiom
list. A dedicated GitHub workflow performs these steps for this directory.

On the author's Windows workspace, use the existing `selfcontrol` Python
and the read-only shared dependency cache:

```powershell
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -X utf8 -B 'E:/我的文件（Vibe Coding）/AI4MATH/小题狂练/admin4-20261201-008/erdos-straus-fixed-denominator-divisors/check_local.py'
```

This helper requires the original batch directory layout. It sends all
heavy Lean/Lake work through `_manager/lean_runner.py` and the public mutex
`Local\AI4MATHSmallProblemsLeanCompiler`. It writes build products only to
this case's `verification/fc-oleans/` directory. Do not use the fresh-machine
cache-download commands on that shared Windows workspace.

## 比较、归属与发布 / Comparison, attribution and publication

`comparison/COMPARISON.md` records the source versions and comparison scope,
including any failed live reads. Existing residue-family proofs are kept as
comparison evidence and are not imported or copied into the new proof.

The new formalization is by WZMStudio (`science-prince`, GitHub id 94740898),
under Apache-2.0. Original statement and source attributions are retained
in `NOTICE` and `source/original-242.lean`. Publication is personal-repository
only, as requested by the user. No official Left to Solve PR or official
CI acceptance is required or claimed. Actual personal publication receipts
are recorded under `publication/` and in the worker's final progress record.
