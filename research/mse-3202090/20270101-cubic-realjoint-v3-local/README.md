# Exact RealJoint V3 passed with pinned Mathlib on the local host

The December 31 [V3 checkpoint](https://github.com/science-prince/ai-math-research-2026/commit/9e8765331d065793c842d9aa1fb84757855f5175) fixed the concrete joint-product association error in CircleCI #765. All 22 standalone modules in the exact RealJoint dependency closure now accepted under released Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Plausible `b7eb3304aeae834b12dda98993a37f6a41f6f0bb`, and the other exact manifest pins. The official Lean release archive SHA-256 also matched the pinned value.

An independent pass checked each exact source hash against the frozen manifest, each output log's actual hash, all 634 named audit lines and their unique alignment with source audit commands, and each compiled object's nonzero size and hash. Only `propext`, `Classical.choice`, and `Quot.sound` are present; no `sorryAx` or errors. In particular, `Cubic590RealJoint.actual_joint_product` is now accepted together with its other three named targets. RealJoint: EXIT0 in 4.953319384 s, .olean 393,960 bytes. Source SHA-256 `ba271c6d66b531e602508d5125ecfb481daf3b30730d1c4fdd7884d2269d566e`, full compiler log `f1f8f4560c1aa49bc53acfcc7d3dc361953401ff71348cc58627a0d0fa2a5813`, object `cf9db136f464890596cebdcaec4d12070a655cc1431ab50292886f138a89fb15`. The older shared aggregate log hash still matches #765, `6fb526b7d217cce1d1f905cde89d0c80add31b96fb05ad245815d897a57a23f4`.

This was a local exact-kernel replay: no CircleCI or Colab run, no official stock checker or submission. This result is the RealJoint gate only; it does **not** assert the 590-cube analytic conclusion or any new finite coverage. All compiler logs, the exact source-address manifest, object-hash receipt, and the phase gates are included. The previous accepted analytic theorem still covers (q<645^3) pending a successful *separate* continuation.

## Reproduce with the pinned public dependencies

Use released Lean 4.33.1 and a separate checkout of the pinned Formal Conjectures tree above, with the manifest unchanged; use an empty scratch directory `W` and log directory `V`. 
1. `python3 prepare.py sources "$W"`, then `python3 prepare.py replay "$W" "$V" pure` with no LEAN_PATH.
2. In the pinned Formal Conjectures checkout, use `lake exe cache get` with the targets listed by `python3 "$RUNNER/prepare.py" cache-args`, then `python3 "$RUNNER/prepare.py" pins "$PWD" actual`.
3. `lake env python3 "$RUNNER/prepare.py" replay "$W" "$V" mathlib`. Accept only the final `ACTUAL_REALJOINT_V3=1` and nonempty audit-checked modules. `RUNNER` is the directory containing this archive's two runner files.
