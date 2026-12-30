#!/usr/bin/env python3
"""Assemble the actual six-phase analytic and weighted band proof stream."""
import hashlib
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
parent = here.parent
prior = parent / "20261230-cubic-canonical-arch-majorant-lean" / "replay.py"
s = subprocess.check_output([sys.executable, str(prior)])
s += (here / "CubicFieldBandProduct.lean").read_bytes()
s += (parent / "20261230-cubic-actual-band-weights-lean" / "CubicActualBandWeights.lean").read_bytes()
for name in (
    "CubicBandEnergy.lean",
    "CubicGridPolynomialGain.lean",
    "CubicBandMassInequalities.lean",
    "CubicBandRatioFloor.lean",
    "CubicGridBandMass.lean",
    "CubicSixPhaseAnalytic.lean",
):
    s += (here / name).read_bytes()
assert hashlib.sha256(s).hexdigest() == "5c3cb3de2cfdf76ce9fea1e3e15b53169b86c42fc4ba971afbae78bd381b41d2"
sys.stdout.buffer.write(s)
