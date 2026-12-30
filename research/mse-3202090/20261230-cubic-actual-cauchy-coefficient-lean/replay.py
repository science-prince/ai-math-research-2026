#!/usr/bin/env python3
"""Assemble the exact original-kernel Cauchy coefficient proof input."""
import hashlib
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
prior = here.parent / "20261230-cubic-exponential-centering-lean" / "replay.py"
s = subprocess.check_output([sys.executable, str(prior)])
s += b"\nset_option maxHeartbeats 1500000\n"
for name in (
    "CubicFactorialCauchy.lean",
    "CubicCompositionCauchy.lean",
    "CubicActualCauchyCoefficient.lean",
):
    s += (here / name).read_bytes()
assert hashlib.sha256(s).hexdigest() == "b3be2cdd1549afdcb4750ccf404a048963c0939940d47a111f3a27ce3e4f01c6"
sys.stdout.buffer.write(s)
