#!/usr/bin/env python3
"""Reconstruct the fully checked ordered-scalar termination stream."""
import hashlib
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
prior = here.parent / "20261230-cubic-discrete-logfactorial-lean" / "replay.py"
s = subprocess.check_output([sys.executable, str(prior)])
for name in (
    "CubicLogTerminalMinor.lean",
    "CubicGeometry750.lean",
    "CubicCost750.lean",
    "CubicGeometryExponentCost.lean",
    "CubicRoundedClosure750.lean",
    "CubicRootAndPowerBounds.lean",
):
    s += (here / name).read_bytes()
assert hashlib.sha256(s).hexdigest() == "8c8d2293334885f523a2ff612a4c18845f69031194e4477bddfdd1042b5a8a47"
sys.stdout.buffer.write(s)
