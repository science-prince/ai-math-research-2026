#!/usr/bin/env python3
"""Assemble the exact canonical archimedean majorant stream."""
import hashlib
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
prior = here.parent / "20261230-cubic-determinant-weighted-limit-lean" / "replay.py"
s = subprocess.check_output([sys.executable, str(prior)])
for name in (
    "CubicCanonicalArchCapacity.lean",
    "CubicPermutationMajorant.lean",
    "CubicArchArgumentBridge.lean",
    "CubicCanonicalArchMajorant.lean",
    "CubicBivariate750ExactLean.lean",
):
    s += (here / name).read_bytes()
assert hashlib.sha256(s).hexdigest() == "72b4b3a2ba6aa39c4905c0bea9f506312bff7c5550314df0c04e6d910eda4627"
sys.stdout.buffer.write(s)
