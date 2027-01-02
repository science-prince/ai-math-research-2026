#!/usr/bin/env python3
"""Construct the exact compact dependency and the checked 64-slot stdin."""
from pathlib import Path
import hashlib
import sys

here=Path(__file__).absolute().parent
root=here.parent
old=root/"20261230-cubic-kernel-block-prototype"/"CubicKernelBlockPrototype.lean"
hyb=root/"20261230-cubic-hybrid-batch-lean"
a=old.read_bytes()
a=a[:a.index(b"def primeCover")].replace(b"import Lean.Elab.Tactic.Grind",b"import Init",1)
a+=b"\nend CubicExponentLift\n"
h=(hyb/"CubicHybridBatch.lean").read_bytes()
h=h[:h.index(b"def primeStarts")]+b"\nend CubicHybridBatch\n"
b=b"\n".join([a,(hyb/"CubicBatchLift.lean").read_bytes(),
              (hyb/"CubicCachedBatch.lean").read_bytes()+b"\n",h])
b=b"\n".join(x for x in b.split(b"\n") if not x.startswith(b"#print axioms"))
b=b.replace(b"/-- Removing only checked nontrivial divisors may over-include composites,\n    but cannot remove any prime-like base. -/\n",b"",1)
assert hashlib.sha256(b).hexdigest()=="5b5451a379bd019f687fc00b7792bdb4d5af84deb925412668c9730e9f67b800"
s=b+b"\n"+(here/"CubicHybridLarger64.lean").read_bytes()
assert hashlib.sha256(s).hexdigest()=="5f6d93a88efbd2c309e8f02e11ecdf51a2261ae18da5119d99d13984a67387b4"
sys.stdout.buffer.write(s)
