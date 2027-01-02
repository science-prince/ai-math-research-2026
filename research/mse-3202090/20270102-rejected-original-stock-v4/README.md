# Exact bounded cubic H2: first original-checker rejection (V4)

**Rejected, not submitted upstream.** This snapshot preserves an actual run of the unmodified original checker on the full one-file candidate for `mse-3202090.R1.H2.R3.H1.R1.H2`. It is not an acceptance receipt, a result for H2 on the official platform, or a solution of the entire MSE question.

- The source was **1,890,716 bytes**, below the exact **1,894,400-byte** lint limit, and original batch lint reported `ok: true` for `OMA.solution` with the exact prerequisite. Lint alone proves nothing.
- The whole original check exited **1**, and the original verdict was **rejected**, with the reason `does not compile (exit 137: killed)`. The original timing was **631.03 s total / 555.52 s Lean**; the independent wrapper measured **633.85 s**, with no wrapper-initiated stop. A kill occurred; its cause is not established.
- The JSON verdict retained only the late end of the Lean output. A separate bounded replay of the unchanged initial source through `CubicPackedPower`, against exactly the same pinned Lean/ancestor, produced exit **1**, with first non-cascading errors at submitted-source line **245** (ambiguous `pass`, interpreted as either `CubicInitSharedPhase.pass` or `MonadWriter.pass`) and line **1454** (stuck `OfNat (Matroid ?m) 1` elaborating the cache structure). Later invalid `CheckedCache` projections are consequences of that cache declaration failure. This bounded replay is not a stock verification.
- The resource trace measures machine-available memory; its attempted subprocess RSS fields did not see the actual Lean process and must not be interpreted as Lean's peak RSS.

## Immutable reproduction

Download `exact-v4.lean.xz`, then run `xz -dk exact-v4.lean.xz`. The original bytes are exactly preserved.

- SHA-256 of original Lean source: `4864b185b4fb909e7328827f93ea1ba1f2b851501dad88dee5932a2862cf5e2c`.
- SHA-256 of the xz blob: `ce0a589d91a39985be144c4e38a457230cbc3b9cb2336be8983c61937cea2f61`.
- Original checker `tools/check.sh` Git blob: `d399e72ec239fd59ca92b7bc720d42580d471c12`.
- Official main snapshot: `f1357d83df2b5ffbe5041ad4c1c808ab96b14295`; Formal Conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; other official blobs and the fixed 1,800 s Lean limit are in the preflight JSON.
- All accompanying logs are raw except this summary. The included exact-source prefix stops before the compact-tail namespace and appends an axiom diagnostic, so traces are clearly distinguished from the full stock rejection.
