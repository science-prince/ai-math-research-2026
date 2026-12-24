# Reproducibility and boundary

Run `bash replay.sh ../toolchain/lean-4.33.1-linux/bin/lean` in the frozen directory. The script checks exact SHA256SUMS, Lean version, and diffs both replay outputs against the stored exact logs. The kernel runs with trust zero, one thread and fatal warnings. Twelve rational-algebra declarations are audited, each depending only on propext, Classical.choice and Quot.sound.

The Python calculation uses exact fractions and directly integrates polynomial profiles and piecewise linear drift/kinetic/moment integrands, checks rational local Taylor residuals, and verifies algebraic virial scaling identities. It does not estimate a continuum eigenvalue or substitute for the proof. Compactness, interval slicing, constrained asymptotics and Airy/Gaussian profiles are proved on paper only, not in the Lean file. This is not official verification.
