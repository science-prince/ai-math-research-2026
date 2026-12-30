#!/usr/bin/env python3
"""Reconstruct exact strict Lean stdin for the hybrid cubic kernel prototype."""
import hashlib
from pathlib import Path
import sys

here=Path(__file__).absolute().parent
prior=here.parent/"20261230-cubic-kernel-block-prototype"/"CubicKernelBlockPrototype.lean"
a=prior.read_bytes()
assert hashlib.sha256(a).hexdigest()=="0987a3c6391116ee460c8827f00d15220e3cd97ac0996737d4c998e1255091c7"
old=b"import Lean.Elab.Tactic.Grind\n"
assert a.startswith(old)
a=b"import Init\n"+a[len(old):]
pieces=[a]+[(here/p).read_bytes() for p in ["CubicBatchLift.lean",
      "CubicCachedBatch.lean","CubicHybridBatch.lean"]]
stdin=b"\n".join(pieces)
assert hashlib.sha256(stdin).hexdigest()=="4ccbb58e40533a81855f80cabdcfeef90b3ffa555258e5ed0dbc46222dbd9b3e"
sys.stdout.buffer.write(stdin)
