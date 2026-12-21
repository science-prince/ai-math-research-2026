# Reproduce the exact local checks

```sh
lean --version
python3 --version
lean --trust=0 --stdin < UnpaddedBouquet.lean
python3 -I -B verify.py
sha256sum -c SHA256SUMS
```

Observed:
```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
Python 3.12.16
```

Both commands exited 0. The 12 arithmetic/guard declarations use only the ordinary Lean base axioms reported in the attached log; the 3 exact finite inventory declarations are kernel-decided with no axioms. No sorry, extra axioms, or native_decide. These are local checks, not an official Lean file or full H3 proof.

The Python replay verified 1,118 local tiles, 160 whole graphs, 1,973,525 actual edges, 11,717 modular rows repaired at both ends, and 60 shared pins. It included 30 literal mixed even-core instances, a largest checked actual-even clique of 88 vertices, and 6 examples whose path-count optimum is exactly N/2. It checks the width and endpoint count against the requested input lengths independently of the tile-building order.

No external writes or GitHub access took place during the service cooldown. This stage should be archived only as the proved subclass; official H3 remains open as far as this work establishes.
