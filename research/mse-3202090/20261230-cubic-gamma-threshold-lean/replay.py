#!/usr/bin/env python3
"""Verify exact reassembly of the thin ideal-free Gamma/ceiling module."""
import hashlib
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
m = here.parent

def get(folder, name):
    return (m / folder / name).read_text(encoding="utf-8")

def part(s, a, b):
    i = s.index(a)
    return s[i:s.index(b, i + len(a))]

ff = "20261230-cubic-discrete-logfactorial-lean"
rounded = "20261230-cubic-rounded-scalar-closure-lean"
limit = "20261230-cubic-determinant-weighted-limit-lean"
minor = "20261230-cubic-same-actual-minor-norm-lean"
d = m / "20261230-cubic-canonical-norm-lean" / "replay.py"
order = subprocess.check_output([sys.executable, str(d)]).decode()
order = part(order, "\nnamespace CubicOrderCore", "\nnamespace CubicSyntheticRoots")
em = get(minor, "CubicScalarEmbedding.lean")
am = get(limit, "CubicFiniteMagnitude.lean")
neg = get(limit, "CubicMagnitudeLimit.lean")
lc = get(minor, "CubicConcreteLogAlgebra.lean")
mode = ("open Lean.Grind Std\nattribute [local instance] Lean.Grind.Semiring.natCast\n"
        "variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]\n")

s = "import Init\nset_option maxHeartbeats 3500000\n"
s += get(ff, "CubicDiscreteLogBounds.lean")
s += get(ff, "CubicLogFactorial.lean")
s += get(rounded, "CubicRootAndPowerBounds.lean")
s += (here / "CubicGamma750.lean").read_text(encoding="utf-8")
s += "\nnamespace CubicFiniteMagnitude\n" + mode + part(am, "structure Magnitude", "omit [LT E]") + "end CubicFiniteMagnitude\n"
s += "\nnamespace CubicMagnitudeLimit\nopen CubicFiniteMagnitude\n" + mode + part(neg, "theorem mag_neg", "theorem mag_sub_reverse") + "end CubicMagnitudeLimit\n"
s += "\nnamespace CubicOrderCore\n" + part(order, "structure C where", "theorem norm_beta_sign")
s += part(order, "section ConjugateBridge", "theorem explicit_cubic_symmetric") + "end ConjugateBridge\nend CubicOrderCore\n"
s += ("\nnamespace CubicScalarEmbedding\nopen Lean.Grind CubicOrderCore\n"
      "attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast\n"
      "variable {E F : Type} [Field E] [Field F]\n"
      + part(em, "structure Embedding", "theorem map_power")
      + part(em, "theorem map_evalInt", "theorem map_alpha_one") + "end CubicScalarEmbedding\n")
s += (here / "CubicUnitGammaBridge.lean").read_text(encoding="utf-8")
s += ("\nnamespace CubicOrderCore\n" + part(order, "def pow (", "theorem norm_pow")
      + "section FieldBridge\nvariable {F : Type} [Lean.Grind.Field F]\nattribute [local instance] Lean.Grind.Ring.intCast\n"
      + part(order, "theorem evalInt_scalar (", "def termValue") + "end FieldBridge\nend CubicOrderCore\n")
s += ("\nnamespace CubicConcreteLogAlgebra\nopen Lean.Grind\nvariable {F : Type} [Field F]\n"
      + part(lc, "def smallEll", "theorem explode_small_ell") + "end CubicConcreteLogAlgebra\n")
for name in ("CubicRealUnit750.lean", "CubicGammaCeilingBridge.lean"):
    s += (here / name).read_text(encoding="utf-8")
data = s.encode("utf-8")
assert hashlib.sha256(data).hexdigest() == "af7aeadf06e99f5e17c33e2fe35dc371deb36cb5f664bfb0aa4ab8b3a35d08f3"
sys.stdout.buffer.write(data)
