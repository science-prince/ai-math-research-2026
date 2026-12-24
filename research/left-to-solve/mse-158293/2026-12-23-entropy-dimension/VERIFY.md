# Verification

Use Lean 4.33.1, release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`:

    lean --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean
    python3 -I -B replay.py
    sha256sum -c SHA256SUMS

Both original invocations returned exit 0. Lean's 24 audits use only
standard axioms (propext, Classical.choice, Quot.sound) or no axioms.
The core is a symbolic integer proof for arbitrary finite admissible
word length and all integer seeds. It proves exact cylinders, their
feasibility, the affine iterate, and three scaled interval-update
inequalities. It does not formalize the 2-adic inverse limit, relative
entropy, real infinite series, ergodic theorem, or Hausdorff dimensions.
The packet is not an executable proof of the official H2.

The replay derives words from the four original branches independently
of the modular affine inverse and combinatorial enumeration. It compares
the full residue-fibre lists, exact parity probabilities, and the
martingale increment identity. Exact rational recurrence checks
periodic points from trace counts, includes branch endpoints, and
verifies the scaled interval relations. Stationary pushforwards use
integer weights. The seed-2 test agrees between the four branches and
the affine integer recurrence, without asserting a limit. Its displayed
finite parity-KL decimals are floating point diagnostics; all stated
counts and collision fractions are exact.
