#!/usr/bin/env python3
"""Recreate the exact concatenated stdin from the four checked source files."""
from pathlib import Path
import hashlib
import sys

if len(sys.argv)!=5:
    raise SystemExit("usage: replay.py CubicOrderedAlgebra.lean CubicLaurentBinomialRankLean.lean CubicLaurentPermutationWindow.lean CubicOrderedRankAdapter.lean")

def strip_import(s):
    prefix=b"\nimport Init\n"
    assert s.startswith(prefix)
    return s[len(prefix):]

a,b,c,d=(Path(x).read_bytes() for x in sys.argv[1:])
stdin=b"\n".join((a,strip_import(b),strip_import(c),d))
assert hashlib.sha256(stdin).hexdigest()=="c842419b1d3da4dd927d163ab5dd16f9d061278d09a98b70734cfab503776b02"
sys.stdout.buffer.write(stdin)
