# Reproduction

Use `bash replay.sh` from any working directory; it defaults to the adjacent
pinned Lean 4.33.1 executable and accepts another path as its first argument.
It validates the manifest, then separately runs strict Lean
`--stdin --threads=1 --trust=0 -DwarningAsError=true` and Python
`-I -B`, checking their complete logs byte for byte. No network is needed.
There are no admitted proofs or extra axioms. Two Lean declarations are
axiom-free; the other ten have only the standard allowed axioms.
The rounded displayed numbers are diagnostic; the interval checks themselves
compare exact fractions. Lean checks the 12 bivariate coefficient rows,
divisibilities, support and finite phase lemmas, not the paper limit theorem.
