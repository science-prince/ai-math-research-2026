#!/usr/bin/env python3
"""Assemble the exact radical and conjugation replay."""
import hashlib
from pathlib import Path
import subprocess
import sys
here = Path(__file__).resolve().parent
m = here.parent

def prior(folder):
    return subprocess.check_output([sys.executable, str(m / folder / "replay.py")]).decode()

def get(folder, name):
    return (m / folder / name).read_text(encoding="utf-8")

def part(s, a, b):
    i = s.index(a)
    return s[i:s.index(b, i + len(a))]

s = prior("20261230-cubic-gamma-threshold-lean")
s += (here / "CubicCardano750.lean").read_text(encoding="utf-8")
o = prior("20261230-cubic-canonical-norm-lean")
s += ("\nnamespace CubicOrderCore\nopen Lean.Grind\nvariable {F : Type} [Field F]\n"
    + part(o, "theorem explicit_cubic_symmetric", "/-- If the same cleared") + "end CubicOrderCore\n")
minor = "20261230-cubic-same-actual-minor-norm-lean"
e = get(minor, "CubicScalarEmbedding.lean")
s += ("\nnamespace CubicScalarEmbedding\nopen Lean.Grind\nattribute [local instance] Lean.Grind.Semiring.natCast\n"
    "variable {E F : Type} [Field E] [Field F]\n"
    + part(e, "theorem map_inverse", "theorem map_list_sum") + "end CubicScalarEmbedding\n")
r = get(minor, "CubicSpecificRootsPure.lean")
s += ("\nnamespace CubicSpecificRoots\nopen Lean.Grind Std CubicOrderCore\nattribute [local instance] Lean.Grind.Semiring.natCast\n"
    "variable {F : Type} [Field F]\n" + part(r, "def upperRoot", "variable {E : Type}") + "end CubicSpecificRoots\n")
s += (here / "CubicActualConjugates750.lean").read_text(encoding="utf-8")
data = s.encode("utf-8")
assert hashlib.sha256(data).hexdigest() == "142914e92ba5489f8b13722c1d5c26579b8ed862adc16c2fbcf5ac9f5b2150d6"
sys.stdout.buffer.write(data)
