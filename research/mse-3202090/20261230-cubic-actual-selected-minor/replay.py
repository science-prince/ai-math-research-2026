#!/usr/bin/env python3
"""Generate the exact audited source from the pinned rank modules."""
import hashlib
from pathlib import Path
from subprocess import check_output
import sys

base=Path(__file__).absolute().parent
repo=base.parent
first=repo/"20261230-cubic-ordered-rank-integration"
rank=repo/"20261230-cubic-rank-select-lean-core"/"CubicRankSelectLean.lean"
binomial=repo/"20261230-cubic-laurent-binomial-rank-lean"/"CubicLaurentBinomialRankLean.lean"
window=repo/"20261230-cubic-laurent-permutation-window"/"CubicLaurentPermutationWindow.lean"
old=check_output([sys.executable,str(first/"replay.py"),str(first/"CubicOrderedAlgebra.lean"),
                  str(binomial),str(window),str(first/"CubicOrderedRankAdapter.lean")])
p=rank.read_bytes()
prefix=b"\nimport Init\n"
assert p.startswith(prefix)
s=b"\n".join((old,p[len(prefix):],(base/"CubicActualSelectedMinor.lean").read_bytes()))
assert hashlib.sha256(s).hexdigest()=="b4b7833ef72cc5f1a0e5ef22ac077e9f60f4b9fdf19f5ec1a8728d804be33920"
sys.stdout.buffer.write(s)
