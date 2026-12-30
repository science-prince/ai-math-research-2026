#!/usr/bin/env python3
"""Exact reassembly of the already-run nominal-parameter proof."""
import hashlib
from pathlib import Path
import sys
here = Path(__file__).resolve().parent
m = here.parent
def get(folder, name):
    return (m / folder / name).read_text(encoding="utf-8")
def part(s, a, b):
    i = s.index(a)
    return s[i:s.index(b, i + len(a))]

s = "import Init\nset_option maxHeartbeats 3500000\n"
s += get("20261230-cubic-discrete-logfactorial-lean", "CubicDiscreteLogBounds.lean")
s += get("20261230-cubic-discrete-logfactorial-lean", "CubicLogFactorial.lean")
s += get("20261230-cubic-rounded-scalar-closure-lean", "CubicGeometry750.lean")
s += get("20261230-cubic-rounded-scalar-closure-lean", "CubicGeometryExponentCost.lean")
s += get("20261230-cubic-actual-small-logs-lean", "CubicScaledError750.lean")
e = get("20261230-cubic-exponential-centering-lean", "CubicExponentialCentering.lean")
s += ("\nnamespace CubicExponentialCentering\nopen Lean.Grind\nattribute [local instance] Lean.Grind.Semiring.natCast\n"
      "variable {F : Type} [Field F]\n"+part(e,"structure ExpLaws","theorem exp_sum")+"end CubicExponentialCentering\n")
s += (here / "CubicNominalParameters750.lean").read_text(encoding="utf-8")
data=s.encode()
assert hashlib.sha256(data).hexdigest()=="5882a95a4c28b812f9418e8d65ebe6f1534f98b133e41e238e63aff0e72693b2"
sys.stdout.buffer.write(data)
