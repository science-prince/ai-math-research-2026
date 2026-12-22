# Verification

- Toolchain: Lean 4.33.1, standard library only. The actual invocation was `lean --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean`, final exit 0. All 12 printed dependency audits contain only propext, Classical.choice and Quot.sound.
- Python independent exact replay was run with isolated mode and no bytecode and exited 0. It compares binomial translation with Horner composition, using Gaussian integers at rational directions with no numerical exponentials; checks 4,096 pairs of rational shifts and 1,152 nonlinear residual coefficient pairs; forms exact parity-code groups permitting genuine two-term matches and checks 16,807 affine-survivor fixtures.
- From a reconstructed directory run `bash replay.sh /absolute/path/to/lean`. Compare the two full logs and frozen hashes.
- No official checker was run; the published work is an exact paper theorem for the scoped analytic class. The kernel verifies auxiliary algebra, not the analytic passages or the independence theorem.
