# Erdős 137: a near-origin obstruction to powerful consecutive products

This is an independent Lean formalization of an elementary consequence of Bertrand's postulate. It is **not a solution of Erdős Problem 137**, and no mathematical novelty or first-formalization claim is made.

For natural numbers `k ≥ 2` and `n ≤ k`, put

\[
P(n,k)=\prod_{j=n+1}^{n+k}j.
\]

The main theorem `Erdos137.NearOrigin.prime_multiplicity_one` produces a prime `p` satisfying

\[
\left\lfloor\frac{n+k}{2}\right\rfloor<p\le n+k,
\qquad v_p(P(n,k))=1.
\]

Thus `P(n,k)` is not powerful. Any hypothetical powerful product in the original problem must have `n > k`. The final theorem checks the exact equivalence between the original root proposition and that restricted search, using only `type_of% @_root_.Erdos137.erdos_137`. The unproved root theorem is never invoked as a proof.

The witness theorem and its three consequences form **one result**, not four separately counted lemmas.

## Proof and contribution

Set `M = n+k` and `m = floor(M/2)`. The hypotheses imply `m ≥ 1` and `n ≤ m`. Bertrand supplies `m < p ≤ 2m ≤ M`. Hence `p` lies in the interval and `M < 2p`. Its only positive multiple in that interval is itself. Summing prime multiplicities over the product gives multiplicity one. The powerful-number definition would require multiplicity at least two, a contradiction.

The proof was written and queued before inspecting existing proof bodies. A later comparison found the same classical idea in the existing perfect-power development. This package contributes a direct, standalone, unconditional certificate for the full `n ≤ k` region, including `n=k`, together with the powerful-product consequence and an exact-root equivalence. Compared with the snapshot's private `short_start`, the input condition is relaxed from `n<k` to `n≤k` and the output exposes primality and location. Its `short_interval` has a different, stronger `p≥k` conclusion under an additional prime-existence hypothesis; we do not claim to dominate that theorem. See [comparison/README.md](comparison/README.md) for the exact comparison and its limits.

## Validation and reproduction

- Lean: `leanprover/lean4:v4.33.1`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Original import: `FormalConjectures.ErdosProblems.«137»`.
- Local result: accepted, including explicit `_root_` guards and all four axiom audits.
- Allowed and observed axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Proof SHA256 is recorded in `proof.sha256` and `verification/local-exact-verdict.json`.

On a fresh Linux machine with the pinned Lean toolchain:

```bash
lake update
lake exe cache get
lake build .lake/packages/formal_conjectures/FormalConjectures/ErdosProblems/137.lean
bash scripts/verify.sh
```

The committed manifest locks all dependencies. `scripts/verify.sh` checks the revisions and proof hash, compiles the proof with explicit root guards, and rejects any axiom outside the permitted set. A dedicated personal-repository workflow performs this independent Linux check.

On the originating Windows workspace, use only `D:/Anaconda3/envs/selfcontrol/python.exe -X utf8 verify_local.py`. That helper is specific to the documented AI4MATH directory layout, reuses the shared pinned artifacts read-only, writes import output inside this case, and sends every heavy compilation through `_manager/lean_runner.py` and the shared Windows mutex. Do not run the Linux instructions against the shared cache.

The upstream statement snapshot deliberately preserves its original placeholders as a **text provenance file**, `source/Original137.lean.txt`; it is not a submitted proof. The proof itself contains no placeholders, additional axioms, or native-decision bypass.

## 中文说明

唯一目标是证明：当 `k≥2` 且 `n≤k` 时，连续积 `(n+1)⋯(n+k)` 存在一个指数恰为 1 的素因子，所以不是强力数。它排除原问题中的整个近起点区域，并以 Lean 精确证明原存在性命题与加上 `n>k` 的命题等价。

这是 Bertrand 定理的已知初等推论之独立形式化与接口加强，不是新数学定理，不是完整 Erdős 137 猜想的解。核验保留原 import、根命名空间守卫、真实日志和三公理审计。只发布个人仓库，不创建官方 PR，不把本机或个人 CI 当作官方验收。

## Sources and attribution

- [Left to Solve original problem](https://lefttosolve.com/problems/Erdos137.erdos_137): original `open` / find-a-proof source; API snapshot preserved under `source/`.
- [Erdős Problems 137](https://www.erdosproblems.com/137): mathematical source linked by the pinned statement.
- Formal Conjectures Authors (2025): source statement and definition of `Nat.Powerful`, Apache-2.0.
- Mathlib contributors: `Nat.exists_prime_lt_and_le_two_mul`, prime factorization, and proof automation, Apache-2.0.
- Existing perfect-power development: the API credits `Genbox` for the parent proof and `EuclidesPinheiro` for its R1 reduction. Related PR references and comparison excerpts are retained without claiming their work as ours.
- This independently authored proof: WZMStudio (`science-prince`), with Codex assistance, 2026-12-01; Apache-2.0.
