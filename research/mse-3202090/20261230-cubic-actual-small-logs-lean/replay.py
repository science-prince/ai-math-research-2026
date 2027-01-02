#!/usr/bin/env python3
"""Assemble the exact tested thin real-log and weighted radius stream."""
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

prior = m / "20261230-cubic-rounded-scalar-closure-lean" / "replay.py"
s = subprocess.check_output([sys.executable, str(prior)]).decode()
limit = "20261230-cubic-determinant-weighted-limit-lean"
am = get(limit, "CubicFiniteMagnitude.lean")
neg = get(limit, "CubicMagnitudeLimit.lean")
lc = get("20261230-cubic-same-actual-minor-norm-lean", "CubicConcreteLogAlgebra.lean")
mode = ("open Lean.Grind Std\nattribute [local instance] Lean.Grind.Semiring.natCast\n"
        "variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]\n")
s += "\nnamespace CubicFiniteMagnitude\n" + mode + part(am, "structure Magnitude", "omit [LT E]") + "end CubicFiniteMagnitude\n"
s += "\nnamespace CubicMagnitudeLimit\nopen CubicFiniteMagnitude\n" + mode + part(neg, "theorem mag_neg", "theorem mag_sub_reverse") + "end CubicMagnitudeLimit\n"
s += ("\nnamespace CubicConcreteLogAlgebra\nopen Lean.Grind\nvariable {F : Type} [Field F]\n"
      + part(lc, "def smallEll", "theorem explode_small_ell") + "end CubicConcreteLogAlgebra\n")
for name in ("CubicSmallLog750.lean", "CubicConcreteSizes750.lean", "CubicScaledError750.lean",
             "CubicActualAnalyticSizes750.lean"):
    s += (here / name).read_text(encoding="utf-8")
data = s.encode("utf-8")
assert hashlib.sha256(data).hexdigest() == "e79f8dfda5c61ac2046c026bf23be2847aca73f1a15cb6dc834ea7c20dab85f1"
sys.stdout.buffer.write(data)
