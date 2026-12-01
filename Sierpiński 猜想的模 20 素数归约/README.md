# Sierpiński 5/n: prime residue reduction modulo 20

This directory gives a standalone proof of the exact equivalence

\[
 (\forall n\ge 2,\ P(n))\quad\Longleftrightarrow\quad
 (\forall p\text{ prime},\ p\equiv1\pmod{20}\Rightarrow P(p)),
\]

where `P(n)` is the original upstream `HasSierpinskiDecomposition n`:
positive natural numbers x,y,z with `5/n = 1/x + 1/y + 1/z` over the rationals.
It also proves that **every prime divisor of any counterexample is 1 modulo
20**. This is a complete reduction to an infinite residual problem. It does
not solve Sierpiński's conjecture.

本目录证明原猜想与“仅对模 20 余 1 的素数成立”的精确等价式，并证明任何反例的
每个素因子都必须模 20 余 1。它可直接用于约数筛选和将后续研究集中到剩余素数类。
这是已知初等方法的独立专项形式化与短证整理，不主张新数学结果或首次形式化，
也不替代既有更强的 R1/R2 筛选。

## Proof and contribution

The proof scales a decomposition from a divisor to its positive multiples.
Four explicit infinite families cover all primes except 1 modulo 20 (with
2 and 5 handled directly). The witnesses and their derivation are in
`independent-derivation.md`. No numerical bound on n or p is imposed.

`Proof.lean` contains the new proof. The corrected `Baseline.lean` retains
only the four R1 families used by the mod-20 result, their shared identity
helper, and scaling. It has no mod-15 family, mod-60 classification theorem,
mod-60 branch, or bridge from a stronger result. The divisor interface,
prime classifier, and final statements are identical in the two files after
renaming calls to the family and scaling helpers. Every retained helper is
reachable from the exact mod-20 goals. The copied helpers retain Krgrocon's
attribution; no claim of a globally shortest baseline is made.
`comparison.json` records a transparent non-comment, non-whitespace character
count of both complete files: **3,336 → 2,967 characters (11.06% fewer)**.
The corrected baseline passed the same original import, root-type guards
and axiom restrictions. The candidate has nine audited declarations and the
corrected baseline has ten, all using only the three permitted axioms.
After also matching the family/scaling names, the count is 3,326 versus 2,967
(10.79% fewer). See `COMPARISON.md` for the exact dependency closure.
This is a comparison with this direct specialization,
not a claim to improve the strongest available congruence restriction or the
finite verification through 10^15.

The earlier **3,900 → 2,967 / 23.92%** claim is withdrawn. That baseline
carried mod-60-specific material, so it was not a fair comparison for the
mod-20 target. Its source and receipts are retained in `comparison-history/`
only to document the correction; they are not the current comparison.

The two candidates considered were Brocard's factorial-square problem and
Sierpiński's 5/n problem. Sierpiński was fixed before the first proof was
written; no other problem was pursued. Public-board reservation is the only
lease used.

## Verification

- Lean: `leanprover/lean4:v4.33.1`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Original import:
  `FormalConjectures.Wikipedia.SierpinskiEgyptianFractionConjecture`.
- `RootGuards.lean` connects the result to the original root conjecture type
  and separately checks the exact independent statements.
- All declared new theorems are audited transitively. The only permitted
  axioms are `propext`, `Classical.choice`, and `Quot.sound`.
- Actual local verdicts, versions, runner timings and logs are under
  `verification/`. Rejected attempts are retained and are not valid results.
- `SHA256SUMS` binds the source and pinned dependency metadata.

The original upstream snapshot contains the open conjecture as an unproved
declaration. Its **type** is used as a guard; the proof never invokes that
declaration's value. Successful transitive audits must contain no `sorryAx`.

## Reproduction

On this shared Windows host, use only the existing selfcontrol environment:

```powershell
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -X utf8 -B ./verify.py
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -X utf8 -B ./verify.py --baseline
```

Run these commands from the original case directory in the worker's root.
`verify.py` reuses the pinned shared artifacts read-only, writes any missing
module artifact inside this case, and enters the shared
`Local\AI4MATHSmallProblemsLeanCompiler` mutex through `lean_runner.py`.
Do not run the fresh-download procedure on the shared host.

On a separate clean Linux machine with elan and Git installed:

```sh
lake update
lake exe cache get
bash scripts/verify.sh
```

The committed manifest pins all dependencies. The script builds only the
original source module and its dependencies, then checks the two complete
proofs, root guards and axiom outputs. This fresh-environment procedure is
provided for reproduction; a clean Linux run is not claimed in this delivery.

## Sources, comparison limits and publication

`source/agent.txt` records the live site brief at 2026-12-01 10:04 UTC:
the parent is in “find a proof” and its residual problem remains open.
The original source and current-main R1/R2 are preserved with hashes. Related
PR metadata and failed network responses are also retained. API reads returned
HTTP 429/500/502/503; an isolated Git fetch recovered main at
`fba3625afa50522260e2eb5135381ccccbef7b6e`. Its R1 blob
`0554d225fabe44df0201372760b1c0de36717496` is identical to the preserved
baseline. The comparison is scoped to this current-main specialization, not
an exhaustive priority or shortest-proof claim.

Publication is solely to `science-prince/ai-math-research-2026`, under
the main-branch root directory `Sierpiński 猜想的模 20 素数归约/`.
The original PR #37 was merged on December 1, 2026 at 18:58:56 UTC+08:00;
the subsequent comparison correction is tracked in the current publication
receipt. The superseded correction PR #39 targeted the old pre-migration
directory and was closed without merging. No official PR is requested,
created, or required. Personal delivery receipts and remote byte comparison
are recorded separately. A personal PR being open does not mean merged, and
absence of CI is not described as CI success.

See `NOTICE.md` and `LICENSE` for attribution and Apache-2.0 terms.
