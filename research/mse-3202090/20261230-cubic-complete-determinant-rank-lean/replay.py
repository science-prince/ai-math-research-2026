#!/usr/bin/env python3
"""Rebuild the exact audited dependency stream and seven determinant modules."""
import hashlib
from pathlib import Path
import re
import sys

here=Path(__file__).absolute().parent
parent=here.parent

def dep(folder,name):
    return (parent/folder/name).read_bytes()

def new(name):
    return (here/name).read_bytes()

def strip_init(s):
    p=b"\nimport Init\n" if s.startswith(b"\n") else b"import Init\n"
    assert s.startswith(p)
    return s[len(p):]

w=dep("20261230-cubic-laurent-permutation-window","CubicLaurentPermutationWindow.lean")
binrank=strip_init(dep("20261230-cubic-laurent-binomial-rank-lean","CubicLaurentBinomialRankLean.lean"))
cn=dep("20261230-cubic-canonical-norm-lean","CubicCanonicalNorm.lean")
a=cn.index(b"section DeterminantOrientation")
end=b"end DeterminantOrientation"
skip=cn.index(b"theorem numeric_det_equals_canonical_expansion",a)
b=cn.index(end,skip)
orientation=(b"\nnamespace CubicCanonicalNorm\nopen Lean.Grind\n"
             b"attribute [local instance] Lean.Grind.Ring.intCast\n"
             +cn[a:skip]+cn[b:b+len(end)]+b"\nend CubicCanonicalNorm\n")
first=b"\n".join((w,new("CubicCompletePermutations.lean"),new("CubicDeterminantListLaws.lean"),
                  new("CubicDeterminantColumnLaws.lean"),binrank,orientation,new("CubicNumericActualDet.lean")))
first=first.replace(b"import Init\n",b"import Init\nimport Init.Data.List.Sort.Lemmas\nimport Init.Data.Rat.Lemmas\n",1)
rank=strip_init(dep("20261230-cubic-rank-select-lean-core","CubicRankSelectLean.lean"))
ordered=strip_init(dep("20261230-cubic-ordered-rank-integration","CubicOrderedAlgebra.lean"))
adapter=dep("20261230-cubic-ordered-rank-integration","CubicOrderedRankAdapter.lean")
selected=dep("20261230-cubic-actual-selected-minor","CubicActualSelectedMinor.lean")
uni=dep("20261230-cubic-actual-taylor-rows","CubicActualTaylorRows.lean")
uni=re.sub(br"^(\n?import [^\n]+\n)+",b"",uni)
bi=dep("20261230-cubic-bivariate-taylor-lean","CubicBivariateTaylor.lean")
s=b"\n".join((first,new("CubicDeterminantPivot.lean"),rank,new("CubicDeterminantElimination.lean"),
              ordered,adapter,selected,uni,bi,new("CubicActualRankAndCoefficients.lean")))
assert hashlib.sha256(s).hexdigest()=="01c895c549893322cd22951a82b1c3f9bff219bbefca7acfe5611e34e6ad4e80"
sys.stdout.buffer.write(s)
