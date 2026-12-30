#!/usr/bin/env python3
"""Generate the audited canonical norm stdin from the pinned modules."""
from pathlib import Path
import hashlib
import sys

here=Path(__file__).absolute().parent
m=here.parent
w=(m/"20261230-cubic-laurent-permutation-window"/"CubicLaurentPermutationWindow.lean").read_bytes()
n=(m/"20261230-cubic-determinant-monomial-norm"/"CubicDeterminantMonomialNorm.lean").read_bytes()
b=(m/"20261230-cubic-laurent-binomial-rank-lean"/"CubicLaurentBinomialRankLean.lean").read_bytes()
f=(here/"CubicCanonicalNorm.lean").read_bytes()
def strip(s):
    p=b"\nimport Init\n" if s.startswith(b"\n") else b"import Init\n"
    assert s.startswith(p)
    return s[len(p):]
data=b"\n".join((w,strip(n),strip(b),f))
assert hashlib.sha256(data).hexdigest()=="e28f22bd0f51cddc1dbdec60f020c47a7c50fd813ff87b4c2b3046b5b9052944"
sys.stdout.buffer.write(data)
