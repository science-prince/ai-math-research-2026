# Actual 840 terminal, error, growth and complex-log adapters

Scope only `mse-3202090.R1.H2.R3.H1`. This local proof batch added four successfully checked component modules for the simpler 840 route, not the integrated analytic cutoff or remaining finite proof:

* `CubicPlain840Terminal.lean`: **EXIT0**, 9.914385404 seconds, two standard-only audits. It converts the comparison with three copies of a uniform positive upper factor to logarithms and derives a contradiction from the written scalar hypotheses.
* `CubicPlain840ErrorScale.lean`: **EXIT0**, 11.727864866 seconds, five standard-only audits. It verifies the uniform exponential error envelope from the unbounded `m,x` growth inequalities, without a finite bound on either variable.
* `CubicPlain840Growth.lean`: **EXIT0**, 9.204565440 seconds, three standard-only audits. It verifies actual positive half-width, the geometric half-width/degree exponential bound, and the normalized factorial count term using the verified ceiling geometry.
* `CubicPlain840LogBounds.lean`: **EXIT0**, 13.745601039 seconds, seven standard-only audits. It establishes the concrete complex log bounds with explicit modulus/correction hypotheses and the real/complex conversions for the actual v3 definitions.

Exact first-failure diagnostics in `diagnostics/`: `CubicPlain840Weights` hit the cast-of-sum/elaboration mismatch at line 90; `CubicPlain840RootScales` used the unqualified endpoint namespace at line 31. Both modules actually exited 1, so no accepted whole-file result is counted. Their body-only repairs are separate candidates. Gamma-use was skipped at this point because RootScales did not finish successfully.

The local toolchain was Lean `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, FC `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; see the pinned source/log digests in `verdicts.json`. Existing v4, v3, constants, geometry, polynomial envelope, and real log adapter passes were only prerequisites; they are not counted again.

No CircleCI/Colab, upstream stock checker or new complete finite grid intervals. The exact cutoff assembly and actual Lean finite certificate beyond 512 grid locations remain separate.
