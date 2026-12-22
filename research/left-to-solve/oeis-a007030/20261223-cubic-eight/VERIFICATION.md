# Reproduction

Run from this folder with Lean 4.33.1 and Python 3.10 or later:
 
    bash replay.sh ../toolchain/lean-4.33.1-linux/bin/lean

An explicit Lean path is accepted. No downloads, data files or extra
packages are needed. The script verifies SHA256SUMS and compares each
program's stdout to the frozen logs, while checking exit status.
Do not use Python -O, since the independent checks use assertions.

Lean reads Core.lean from stdin with one thread, trust 0 and warnings
as errors. The nine axiom audits are standard-only or empty. The
main checked declarations are exact_path_criterion (all positive
path lengths and arbitrary choices of marked faces) and
ring_every_subset. This does not claim to kernel-check the full
computational graph census or official registered target.
