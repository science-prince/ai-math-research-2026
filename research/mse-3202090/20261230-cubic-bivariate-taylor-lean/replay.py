#!/usr/bin/env python3
"""Recreate the exact Lean stdin from the univariate and bivariate modules."""
from pathlib import Path
import hashlib
import sys

if len(sys.argv)!=3:
    raise SystemExit("usage: replay.py FIRST.lean CubicBivariateTaylor.lean")
a,b=[Path(p).read_bytes() for p in sys.argv[1:]]
s=a+b"\n"+b
assert hashlib.sha256(s).hexdigest()=="32a417ec6ed49b545c9d79b0fce3ebc1b95f90cfd6322edf2ecea68d7b87aea2"
sys.stdout.buffer.write(s)
