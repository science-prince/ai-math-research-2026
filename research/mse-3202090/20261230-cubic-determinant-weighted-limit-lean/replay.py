#!/usr/bin/env python3
"""Assemble the exact integer-weight majorant and limit proof."""
import hashlib
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
prior = here.parent / "20261230-cubic-actual-cauchy-coefficient-lean" / "replay.py"
s = subprocess.check_output([sys.executable, str(prior)])
for name in (
    "CubicFiniteMagnitude.lean",
    "CubicActualMajorant.lean",
    "CubicMagnitudeLimit.lean",
    "CubicDeterminantLimit.lean",
):
    s += (here / name).read_bytes()
assert hashlib.sha256(s).hexdigest() == "5cc28abf510f07d30d9bfdf59e17f5c50ae131cfd5b99f5fb18cfbd1dd10a433"
sys.stdout.buffer.write(s)
