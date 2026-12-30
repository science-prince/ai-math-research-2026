#!/usr/bin/env python3
"""Reassemble pinned earlier interfaces and the exact same-minor proof."""
import hashlib
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
m = here.parent

def src(folder, name):
    return (m / folder / name).read_text(encoding="utf-8")

def part(s, a, b):
    i = s.index(a)
    return s[i:s.index(b, i + len(a))]

def ns(name, imports, terms):
    return "\nnamespace " + name + "\n" + imports + terms + "end " + name + "\n"

prior = m / "20261230-cubic-canonical-norm-lean" / "replay.py"
base = subprocess.check_output([sys.executable, str(prior)]).decode()
base = base.replace("import Init", "import Init\nimport Init.Data.List.Sort.Lemmas", 1)
unit = src("20261230-cubic-order-lean-core", "CubicOrderCore.lean")
full_det = "20261230-cubic-complete-determinant-rank-lean"
capacity = "20261230-cubic-canonical-arch-majorant-lean"
limit = "20261230-cubic-determinant-weighted-limit-lean"
perm = src(full_det, "CubicCompletePermutations.lean")
orient = src(full_det, "CubicNumericActualDet.lean")
entry = src("20261230-cubic-actual-selected-minor", "CubicActualSelectedMinor.lean")
deg = src(capacity, "CubicCanonicalArchCapacity.lean")
mag = src(limit, "CubicFiniteMagnitude.lean")
neg = src(limit, "CubicMagnitudeLimit.lean")
norm_const = src(capacity, "CubicPermutationMajorant.lean")
cast = src(capacity, "CubicArchArgumentBridge.lean")
cauchy = src("20261230-cubic-actual-cauchy-coefficient-lean", "CubicActualCauchyCoefficient.lean")
exp = src("20261230-cubic-exponential-centering-lean", "CubicExponentialCentering.lean")
mag_fields = "variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]\n"
f_fields = "variable {F : Type} [Field F]\n"
e_fields = "variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]\n"
nat_cast = "attribute [local instance] Lean.Grind.Semiring.natCast\n"
nat_int_cast = "attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast\n"

s = base
s += ns("CubicOrderCore", "",
    part(unit, "def adjFirst", "theorem eq_fields") +
    part(unit, "theorem mul_assoc", "theorem matrix_mul") +
    part(unit, "theorem adjugate_check", "theorem norm_beta_sign") +
    part(unit, "theorem mul_add", "theorem norm_pow") +
    part(unit, "theorem difference_of_powers", "end CubicOrderCore"))
s += part(perm, "namespace CubicCompletePermutations", "theorem list_permutation_fns_injective") + "end CubicCompletePermutations\n"
s += ns("CubicNumericActualDet", "open Lean.Grind CubicCompletePermutations\n",
    part(orient, "noncomputable def completeChoices", "theorem valid_word_term_eq"))
s += ns("CubicActualSelectedMinor", "open Lean.Grind\n",
    part(entry, "def decodeRow", "def encodeRow") +
    f_fields + "attribute [local instance] Semiring.natCast\n" +
    part(entry, "def laurentEntry", "theorem raw_combo_eq"))
s += ns("CubicCanonicalArchCapacity", "", part(deg, "def rowDegree", "theorem canonical_rows"))
s += ns("CubicFiniteMagnitude", "open Lean.Grind Std\n" + nat_cast,
    part(mag, "variable {F E : Type}", "omit [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in\ntheorem magnitude_ecoef") +
    part(mag, "theorem integer_power_mul", "theorem pow_le_of_one_lt"))
s += ns("CubicMagnitudeLimit", "open Lean.Grind Std CubicFiniteMagnitude\n" + mag_fields,
    part(neg, "theorem mag_neg", "theorem mag_sub_reverse"))
s += ns("CubicPermutationMajorant", "open Lean.Grind Std CubicFiniteMagnitude CubicMagnitudeLimit\n" + nat_int_cast + mag_fields,
    part(norm_const, "theorem magnitude_int_cast", "theorem actual_perm_sign_magnitude"))
s += ns("CubicArchArgumentBridge", "open Lean.Grind Std\n" + nat_cast + e_fields,
    part(cast, "theorem cast_nat_strict", "def geometricG"))
s += ns("CubicActualCauchyCoefficient", "open Lean.Grind CubicSyntheticRoots CubicNumericActualDet CubicCompletePermutations\nattribute [local instance] Lean.Grind.Ring.intCast\n" + f_fields,
    part(cauchy, "theorem numeric_det_complete_row_term", "theorem perm_coefficient_merged"))
s += ns("CubicExponentialCentering", "open Lean.Grind\n" + nat_cast + f_fields,
    part(exp, "structure ExpLaws", "theorem exp_sum") + part(exp, "def phaseAvg", "def tau"))
for name in (
    "CubicActualRootValues.lean",
    "CubicSameActualMinor.lean",
    "CubicScalarEmbedding.lean",
    "CubicSpecificRootsPure.lean",
    "CubicCenterNormCancellation.lean",
    "CubicConcreteLogAlgebra.lean",
):
    s += (here / name).read_text(encoding="utf-8")
data = s.encode("utf-8")
assert hashlib.sha256(data).hexdigest() == "dca5f0547fdc1c7cbbad3ac5c8017e7ec891edd0430547c8a3fba9be709a8c57"
sys.stdout.buffer.write(data)
