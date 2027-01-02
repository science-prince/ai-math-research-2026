#!/usr/bin/env python3
"""Assemble the exact input for the binomial and exponential centering proof."""
import hashlib
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
prior = here.parent / "20261230-cubic-complete-determinant-rank-lean" / "replay.py"
s = subprocess.check_output([sys.executable, str(prior)])
for name in (
    "CubicTriangularDeterminant.lean",
    "CubicBinomialTriangularSpan.lean",
    "CubicActualCentering.lean",
    "CubicExponentialCentering.lean",
):
    s += (here / name).read_bytes()
assert hashlib.sha256(s).hexdigest() == "d31d1ba8719e2acb6b4558e155d906adad60ba633261e97f0df1084e1b94a320"
sys.stdout.buffer.write(s)
