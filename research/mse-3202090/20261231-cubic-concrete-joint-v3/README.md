# Actual concrete same-minor integration, v3

Target `mse-3202090.R1.H2.R3.H1`. This is the first successful Lean check of the actual same-concrete-root, same-selected-minor module. It is not the entire registered cubic leaf, and is not the upstream stock checker.

* `concrete_selected_minor_sandwich` takes one exact selected minor and constructs the cubic order element and its actual three root evaluations. It compares the exact common-denominator norm lower bound to the two-variable Taylor majorant for each of the same three centered determinants.
* `concrete_choose_same_minor` also obtains the nonzero columns from the real rank theorem and field embedding; the other embeddings use **those exact columns**, not independently chosen minors. The geometric grid/capacity conditions and polynomial majorant are explicit inputs.

The five line-only repair to the [original failed frozen v2](../20261231-cubic-concrete-joint-v2-diagnostic/) specializes `Complex.exp_add`, normalizes concrete real-to-complex casts after the logarithm, and uses explicit `Int.cast_injective`/`Nat.cast_injective` for three casts. No theorem statement, constant, or selected-minor definition changed.

One isolated local scope ran the exact four modules with released Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), FC `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and the original public Plausible manifest pin. See `verdicts.json` for exact dependency timings and hashes. The v4 aggregate and unchanged original Mathlib root and Taylor adapters each produced their `.olean` in the same scope before the joint file ran.

Actual joint verification used the equivalent shell form, from the pinned FC environment, where `MODULES` is the staging directory for those exact three `.olean` dependencies and this exact source file:

```bash
timeout --signal=TERM --kill-after=5s 85s lake env bash -c \
  'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; exec lean --threads=2 "$2.lean"' \
  _ "$MODULES" ConcreteMinorSandwich
```

Actual joint exit **0**, elapsed **12.960553695 seconds**, with **10 standard-only axiom audits** and no compiler errors or `sorryAx`. Its three warnings are harmless tactic-style/unused-simp lint. Exact source SHA-256 `6e86806f1a485dbf7824f17b7d3dce773e78595717f93a98152ba0d8fa2fafa9`. The 1,848-byte raw joint log has SHA-256 `087d2f211405eff99d31b3fa6e835a035e5d3be530f0ced733ded82a67bb8b48`.

Still outstanding: concrete ceiling-geometry and polynomial/scalar estimates (the independent plain 840 paper path is [here](../20261231-cubic-plain-840/)), the large finite residue certificate, and the final exact stock checker. No new finite interval was checked; actual Lean finite coverage remains 512 grid slots. No CircleCI or Colab jobs, credits, or upstream submissions were used.
