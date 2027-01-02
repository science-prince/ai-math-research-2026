#!/usr/bin/env python3
"""Assemble the exact audited centered-norm stream from immutable earlier packets."""
import hashlib
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
m = here.parent

def get(folder, file):
    return (m / folder / file).read_text(encoding="utf-8")

def old(folder):
    return subprocess.check_output([sys.executable, str(m / folder / "replay.py")]).decode()

def excerpt(s, a, b):
    k = s.index(a)
    return s[k:s.index(b, k + len(a))]

def ns(n, imports, terms):
    return "\nnamespace " + n + "\n" + imports + terms + "end " + n + "\n"

det = "20261230-cubic-complete-determinant-rank-lean"
center = "20261230-cubic-exponential-centering-lean"
p = old("20261230-cubic-same-actual-minor-norm-lean")
i = p.index("\nnamespace CubicCompletePermutations") + 1
end = "end CubicCompletePermutations\n"
j = p.index(end, i) + len(end)
s = p[:i] + get(det, "CubicCompletePermutations.lean") + p[j:]
s += get(det, "CubicDeterminantListLaws.lean")
s += ns("CubicNumericActualDet",
    "open Lean.Grind CubicCompletePermutations CubicDeterminantListLaws\n"
    "attribute [local instance] Lean.Grind.Ring.intCast\n"
    "variable {F : Type} [Field F]\n",
    excerpt(get(det, "CubicNumericActualDet.lean"), "theorem valid_word_term_eq",
        "theorem complete_numeric_det_equal_rows"))
s += ns("CubicDeterminantElimination", "open Lean.Grind CubicDeterminantListLaws\n"
    "variable {F : Type} [Field F]\n",
    excerpt(get(det, "CubicDeterminantElimination.lean"), "theorem replace_row_add",
        "theorem replace_row_smul"))
s += ns("CubicActualSelectedMinor", "",
    excerpt(get("20261230-cubic-actual-selected-minor", "CubicActualSelectedMinor.lean"),
        "def encodeRow {K L : Nat}", "theorem mem_rowsRaw {K L : Nat}"))
base = old(det)
fac = base.index("def fac : Nat")
s += ns("CubicDeterminantConstants", "", base[fac:base.index("\n\n", fac) + 2])
s += get(center, "CubicTriangularDeterminant.lean")
s += get(center, "CubicBinomialTriangularSpan.lean")
s += excerpt(get(center, "CubicActualCentering.lean"), "namespace CubicActualCentering",
    "variable [LE F] [LT F]") + "\n#print axioms centered_minor_eq\nend CubicActualCentering\n"
exp = get(center, "CubicExponentialCentering.lean")
s += ns("CubicExponentialCentering",
    "open Lean.Grind CubicActualSelectedMinor CubicSyntheticRoots CubicActualCentering CubicNumericActualDet\n\n"
    "attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast\n"
    "variable {F : Type} [Field F]\n",
    excerpt(exp, "theorem exp_sum", "def phaseAvg") + excerpt(exp, "def tau", "#print axioms pow_exp")
      + "\n#print axioms centered_exponential_determinant\n")
s += (here / "CubicClosedNormLink.lean").read_text(encoding="utf-8")
blob = s.encode("utf-8")
assert hashlib.sha256(blob).hexdigest() == "04d5da8cb7a16d9fb648e463dd0a0b5839dcce242cbacf2b3166ae07be96af4c"
sys.stdout.buffer.write(blob)
