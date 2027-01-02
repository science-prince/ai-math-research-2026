#!/usr/bin/env python3
"""Assemble the checked standalone factorial proof and the exact polyScale definitions."""
import hashlib
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
m = here.parent

def get(folder, file):
    return (m / folder / file).read_text(encoding="utf-8")

def excerpt(s, a, b):
    i = s.index(a)
    return s[i:s.index(b, i + len(a))]

def ns(n, imports, terms):
    return "\nnamespace " + n + "\n" + imports + terms + "end " + n + "\n"

s = "import Init\nset_option maxHeartbeats 4000000\n"
for name in ("CubicDiscreteLogBounds.lean", "CubicLogFactorial.lean"):
    s += (here / name).read_text(encoding="utf-8")
band = get("20261230-cubic-actual-band-weights-lean", "CubicActualBandWeights.lean")
s += ns("CubicBandBounds", "", excerpt(band, "def span (", "def leftTail"))
cap = get("20261230-cubic-canonical-arch-majorant-lean", "CubicCanonicalArchCapacity.lean")
s += ns("CubicCanonicalArchCapacity", "", excerpt(cap, "def rowDegree", "def rowPhase"))
d = m / "20261230-cubic-complete-determinant-rank-lean" / "replay.py"
p = subprocess.check_output([sys.executable, str(d)]).decode()
i = p.index("def fac : Nat")
s += ns("CubicDeterminantConstants", "", p[i:p.index("\n\n", i) + 2])
sc = get("20261230-cubic-six-phase-analytic-lean", "CubicGridPolynomialGain.lean")
s += ns("CubicGridPolynomialGain",
    "open Lean.Grind\nattribute [local instance] Lean.Grind.Semiring.natCast\n"
    "variable {E : Type} [Field E]\n"
    "open CubicBandBounds CubicCanonicalArchCapacity CubicDeterminantConstants\n",
    excerpt(sc, "def halfSpan", "theorem half_span_mag") +
    excerpt(sc, "def polyScale", "theorem polynomial_normalization"))
s += (here / "CubicLogActualScale.lean").read_text(encoding="utf-8")
data = s.encode("utf-8")
assert hashlib.sha256(data).hexdigest() == "b64d412cb1f64a4445c3378ffadfe390bd566f55bd76da0512b7cc366af7b882"
sys.stdout.buffer.write(data)
