# Reproduction and verification scope

Pinned Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, release),
full stdin checking with a single thread, trust level zero and warnings fatal.

    lean --stdin --threads=1 --trust=0 -DwarningAsError=true <Core.lean
    python3 replay.py
    sha256sum -c SHA256SUMS

All nine printed Lean theorem audits depend on only propext, Classical.choice
and Quot.sound; no sorry, axiom command or native_decide. The exact rational
Python 3 replay checks finite scalar minimax by comparing observed fibers
against independent noise differences, rational path identities using the
tridiagonal form and direct interval integration, and transformed box Fisher
matrices by direct 2×2 inversion. No Lean claim about the continuum theorem
(★), no official verifier run, and no public repository writes.

The packet uses the original MathOverflow source and a primary author-hosted
paper for background. Do not interpret this as live canonical endpoint
verification, a priority claim, or official acceptance.
