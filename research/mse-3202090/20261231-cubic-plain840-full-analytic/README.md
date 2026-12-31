# Kernel-checked full analytic upper bound for the even cubic equation

Exact registered context: `mse-3202090.R1.H2.R3.H1`. This is the completed
analytic half, not a completed finite or official submission.

```lean
theorem q_upper_even (p q m : Nat)
    (hp : p.Prime) (hq : q.Prime) (oq : Odd q) (qp : q < p)
    (hm : 14 ≤ m) (even : m % 2 = 0)
    (eqn : p ^ 3 = q ^ m + (p - q)) :
    q < 592704000
```

The actual proof derives the sign and integral cubic unit, obtains
`m > 13300` from the exact real unit threshold, and chooses a single
nonzero Laurent determinant minor by real rank. It uses that one
set of columns at the real root and both complex conjugates. The
exact algebraic norm lower bound is compared with the three concrete
Taylor upper bounds using the actual geometry, uniform selected-column
polynomial envelope, and checked root log estimates. The final strict
scalar budgets are all proved. There is no hypothesis supplying a
minor, an assumed norm lower bound, a free real/complex root or log
estimate, an exponent threshold, a scalar width estimate, or a finite
certificate. This is the deliberately simpler radius-840 route,
where `840^3 = 592704000`; the smaller paper 675 cutoff is unchanged
and is not claimed kernel-checked here.

## Actual pinned development check

| New accepted module | Exit | Wall seconds | Axiom audits |
|---|---:|---:|---:|
| CubicPlain840SameMinorGlue | 0 | 9.988464489 | 4 |
| CubicPlain840FullAnalytic | 0 | 9.753513060 | 1 |

The final raw audit is exactly:

```text
'CubicPlain840FullAnalytic.q_upper_even' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All dependencies also actually passed their unchanged scoped replays;
they are not counted as new stages. Logs/source hashes and the run
status extraction are present. The unchanged historical "unrun"
comments in the exact source bytes were not rewritten after the check;
the actual EXIT0/log records settle their status. The preceding
[exact Glue failure and associativity-only repair](../20261231-cubic-plain840-weight-gamma-fifth/)
are retained separately.

Build with Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, FC
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, and manifest-pinned public
Plausible `b7eb3304aeae834b12dda98993a37f6a41f6f0bb`. Use the exact
module order in `run-status.extract.txt` and sources in
`sources.manifest.json`; the aggregate root source is reproducibly
assembled by the previous exact composer. The actual runner called
the following commands in a pinned Lake environment with the compiled
module directory added to the Lean search path:

```sh
timeout --signal=TERM --kill-after=5s 60s lean --threads=2 -o CubicPlain840SameMinorGlue.olean CubicPlain840SameMinorGlue.lean
timeout --signal=TERM --kill-after=5s 100s lean --threads=2 -o CubicPlain840FullAnalytic.olean CubicPlain840FullAnalytic.lean
```

No local permanent workspace or remote compute change; no CircleCI
or Colab jobs/credits. The original official stock checker was not run.

## Remaining scope

The external first-billion independent dual exact replay covers the
entire smaller-q side for all admissible exponent classes. The Lean
finite certificate, however, still covers only the previous 512 eligible
q-grid slots in two separately completed blocks. No new finite window was
run here. The exact registered wrapper, complete finite-range certificate,
lawful stock-ready single-file assembly, and actual official checker
acceptance are separate remaining obligations.
