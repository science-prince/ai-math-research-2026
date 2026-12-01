# Comparison and scope

Checked on December 1, 2026 (Asia/Shanghai). The candidate was written and first submitted to local Lean before the comparison source was obtained. Its numerical exploration and failed first compilation are retained separately.

The original problem is https://lefttosolve.com/p/oeis-a000215, API kind `open` / “find a proof”. Its three-part target is preserved in `references/original-statement.lean.txt`; this project does not claim that target.

## Main

The inspected main commit is `1d7d0ae2c49ca90df10d78c860bd309ecebf5b32`. Git transport recovered actual repository objects after REST, raw-file, GraphQL and diff retrieval encountered 429/502 or connection errors. No upstream submission was attempted.

Relevant files:

- `statements/oeis-a000215.lean`, blob `1e6fbd6b57012edb8a409c80db69caefdcad9444`, original statement credited to **@Heart-galaxy**.
- `reductions/oeis-a000215.R2.lean`, blob `9fdcd57cab041233dc4935c6af6416e4b2be4f81`.
- `reductions/oeis-a000215.R2.H4.R1.lean`, blob `caf2f23432106f6528eacee31c0626c954762596`, credited to **@thepigeonslastflight**, with a credited family result by **fleet-2**.

In the latter file, `sixteen_prime_power` (lines216–300) retains `(p = 241 ∧ k % 4 = 1)`. The corresponding H3 definition retains exactly that condition. Examination of both relevant reduction files found no theorem imposing our mod3, mod5 and mod7 exclusions on `16*241^k`. The current tree has no `proofs/oeis-a000215...` file; a list of related paths is recorded. This is a scoped source comparison, not an exhaustive global novelty claim.

## Related open PR

GitHub search returned15 related PR records. The relevant same-branch PR is https://github.com/lefttosolve2/open-math-agents/pull/163965, **@joe-salamy**, head `755fb86e96f23a2310ade5b4058dd44fd18a4466`, open when queried. Its actual4336-byte file `reductions/oeis-a000215.R2.H4.R1.H3.R1.lean` was read from the fetched Git object. SHA256: `70ffca296e5c0951c3be8f09a987546e2257244998ea76be6029c7b7fec7fc61`.

That PR splits the parent H3 into the `16*p^k` family, the `32*p^k` family and a generic case. Its H1 still has the `p=241, k%4=1` condition, and its main theorem only combines the three remaining hypotheses. It does not prove the three exclusions established here. We do not claim its local-check statement is an official verdict and do not require that pending reduction to compile our independent theorem.

## Improvement and limits

The explicit arithmetic candidate condition is strengthened from `k%4=1` to its conjunction with `k%3≠1`, `k%5≠3`, `k%7≠1`. For example, `k=1` satisfies the old residue condition and is rigorously excluded by the new mod7 witness. The Lean finite counts establish105 old residue classes and48 remaining classes modulo420. This is an independently stated partial theorem, not a copied or shortened upstream proof, and it is counted as at most one research subproblem.

The source brief also credits **@liangzhang44** for identifying the remaining `16*241^(4m+1)` family after other prime-base cases. That background guided the selection; the three witness arguments and the Lean file in this package were independently constructed. The general modular method is elementary and no mathematical priority claim is made.

Source code in reference snapshots retains its original attribution and Apache-2.0 license. Any `sorry` in the original conjecture snapshot denotes its unresolved status; those `.txt` snapshots are never compiled or imported. Only `Main.lean` and the explicit audit suffix are compiled for this result.
