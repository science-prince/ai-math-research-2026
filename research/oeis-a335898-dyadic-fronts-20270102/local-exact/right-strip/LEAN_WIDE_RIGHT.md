# Exact wide right strip in the kernel

This extends the [local exact left-front/principal-plateau verification](../EXACT_LOCAL.md)
on the official Booker–Alkan recurrence. Lean 4.33.1 has checked
`A335898Dyadic.exact_wide_right` and
`A335898Dyadic.exact_wide_right_binary`, in the unchanged definitions
of the stated sequence and previously certified local front parameters.
This is an exact official-sequence theorem in a local Lean module, **not**
an unchanged original stock acceptance, an official submission, or
a solution of surjectivity or the two rise-scaling leaves.

For level j≥0 use (V=2^{j+3}), (R=mathrm{Right}(j)), and the
previous front (Q=mathrm{PreviousRight}(j)), with Q=28 at j=0.
For each offset i, the Boolean drive checks whether
(a(Q+1+lfloor i/Vfloor)=V/2+1).
The cooling word (c) begins at (c_0=0,c_1=g_0), and
(c_{i+2}=g_{i+1}(1-c_i)(1-c_{i+1})).
The checked conclusion, for all (0≤u≤Q+1), is
```
a(R+u) = V + c[max(u-1,0)] + c[u].
```
The two adjacent tags cannot both be one, so the whole strip is
binary, not just its first periodic collar. The finite seed and
the induction to every higher level are checked for the official a.

The abstract `A335898WideRight.right_wide_step` first formalizes
both quotient gates and the exact response to an arbitrary preceding
binary strip. It avoids any recurrence table assumptions except the
stated initial values, flat previous interval, and prior strip.
The exact wrapper supplies those hypotheses with the established
front modules and the first finite seed. The density and rank
asymptotics in the earlier paper are not formally certified by this module.

## Actual checks and reconstruction

- `WideRightCore.lean` checked with Init, `--threads=1 --trust=0`,
  raw successful V3 run 3.078 s. The exact conditional declaration
  uses propext, Classical.choice, Quot.sound and no sorryAx.
- `ExactWideRight.lean` checked in the version-pinned cached context
  with the original sequence definition and audited prefix, one thread;
  52.976 s actual, EXIT 0. Both declarations use precisely
  propext, Classical.choice, Quot.sound with no sorryAx.
- The immutable prerequisites are the preceding
  [local verification at commit 583ede8f](https://github.com/science-prince/ai-math-research-2026/tree/583ede8f0cc52aa29f259aec264b7ac4a1276aec/research/oeis-a335898-dyadic-fronts-20270102/local-exact).
  Formal Conjectures is pinned to 9097e2f90e66d2f6244209cb1c07f7120d17ec53;
  Mathlib is pinned to 0df444a360eaa60ab8c11dca51a86af692955474.
  Verbatim upstream source/prefix validation and the source credit
  are included there. No new claim is made for upstream band induction.

Regenerate the prerequisite modules by the preceding exact-local instructions.
With their output, the official statement module, and current files
on LEAN_PATH, compile `WideRightCore.lean` first and then
`ExactWideRight.lean`, each with one Lean thread and `-o` to define
its module object. The raw outputs carry the actual typed axiom audit.
