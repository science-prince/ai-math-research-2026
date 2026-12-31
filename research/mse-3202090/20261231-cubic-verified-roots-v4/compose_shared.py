#!/usr/bin/env python3
"""Assemble the candidate shared analytic/norm/root dependencies (stock Lean + Grind).

The archive's validated, unchanged canonical arch replay is the base.
No Lean verification or stock acceptance is asserted by this composer.
Use a checkout of PR #457 at 1e4ab3e79a0850527b90daeceb2facf61c34e003.
Provide CubicVerifiedRoots.lean obtained from the immutable CircleCI
success checkout at commit 3644e2e7805a0674a79c671bf085ed435f473ae1.
Usage: python3 compose_shared.py REPO_CHECKOUT ORIGINAL_ROOTS_LEAN > CubicVerifiedRoots.lean
"""
import hashlib
from pathlib import Path
import re
import subprocess
import sys

repo, original = Path(sys.argv[1]), Path(sys.argv[2])
d = repo / "research" / "mse-3202090"

def file(folder, name):
    return (d / folder / name).read_text(encoding="utf-8")

def check_sha(data, sha):
    seen = hashlib.sha256(data).hexdigest()
    if seen != sha:
        raise ValueError("input SHA mismatch: " + seen)

def blocks(data, name, multiplicity):
    marker = "namespace " + name + "\n"
    end_marker = "\nend " + name + "\n"
    starts = [m.start() for m in re.finditer(r"(?m)^" + re.escape(marker), data)]
    if len(starts) != multiplicity:
        raise ValueError("wrong multiplicity for " + name + ": " + str(len(starts)))
    pieces = []
    for start in starts:
        end = data.index(end_marker, start) + len(end_marker)
        pieces.append("\n" + data[start:end] + "\n")
    if name == "CubicScalarEmbedding":
        assert "theorem map_inverse" in pieces[1] and "theorem map_neg" in pieces[1]
    return "".join(pieces)

arch = subprocess.check_output([
    sys.executable, str(d / "20261230-cubic-canonical-arch-majorant-lean" / "replay.py")
])
check_sha(arch, "72b4b3a2ba6aa39c4905c0bea9f506312bff7c5550314df0c04e6d910eda4627")
roots = original.read_bytes()
check_sha(roots, "142914e92ba5489f8b13722c1d5c26579b8ed862adc16c2fbcf5ac9f5b2150d6")
roots = roots.decode()
s = arch.decode()
assert "namespace CubicOrderCore\n" not in s, "unexpected order namespace in arch stream"

# Reuse the entire checked integral-order proof through integral_unit_packet.
# The monomial stream had a duplicate, narrower order prefix. Its later
# evaluation and monomial-denominator namespace tail does not redefine
# anything from the full order file (verified by declaration comparison).
order = file("20261230-cubic-order-lean-core", "CubicOrderCore.lean")
mon = file("20261230-cubic-determinant-monomial-norm", "CubicDeterminantMonomialNorm.lean")
s += "\n" + order + "\nnamespace CubicOrderCore\n" + mon[mon.index("section ConjugateBridge\n"):]

# The arch replay already imported the DeterminantOrientation definitions
# up to before numeric_det_equals_canonical_expansion. Add the verified
# norm prefix plus that final orientation theorem, without shadowing.
cn = file("20261230-cubic-canonical-norm-lean", "CubicCanonicalNorm.lean")
cut = cn.index("section DeterminantOrientation\n")
tail_start = cn.index("theorem numeric_det_equals_canonical_expansion", cut)
tail_end = cn.index("\nend DeterminantOrientation", tail_start)
assert "def rawLaurentArray" in s and "theorem numeric_det_equals_canonical_expansion" not in s
s += cn[:cut] + "section DeterminantOrientation\n\nvariable {F : Type} [Field F]\n\n"
s += cn[tail_start:tail_end] + "\nend DeterminantOrientation\nend CubicCanonicalNorm\n"

same = "20261230-cubic-same-actual-minor-norm-lean"
for n in ("CubicActualRootValues", "CubicSameActualMinor", "CubicCenterNormCancellation", "CubicConcreteLogAlgebra"):
    assert "\nnamespace " + n + "\n" not in s
    s += "\n" + file(same, n + ".lean") + "\n"
s += file("20261230-cubic-exact-centered-norm-lean", "CubicClosedNormLink.lean")

# Same exact root interfaces that were successfully instantiated at #678.
for n in ("CubicDiscreteLogBounds", "CubicLogFactorial", "CubicRootAndPowerBounds",
          "CubicScalarEmbedding", "CubicSpecificRoots", "CubicCardano750",
          "CubicActualConjugates750"):
    assert "\nnamespace " + n + "\n" not in s, "unexpected overlap: " + n
    s += blocks(roots, n, 2 if n == "CubicScalarEmbedding" else 1)
s += """
#check CubicOrderCore.integral_unit_packet
#check CubicActualConjugates750.construct_cubic_packet
#check CubicActualRankAndCoefficients.actual_laurent_minor_complete
#check CubicClosedNormLink.same_centered_minor_norm_lower
#check CubicCanonicalArchMajorant.canonical_centered_arch_bound
"""
# Preserve every original Lean import; only move/de-duplicate the commands.
# The known full order replay uses Lean.Elab.Tactic.Grind, not Init.
imports = re.compile(r"(?m)^import [A-Za-z][A-Za-z0-9_.]*(?:[ \t]*)\n")
hdr = list(dict.fromkeys(imports.findall(s)))
assert "import Lean.Elab.Tactic.Grind\n" in hdr
body = imports.sub("", s)
assert not re.search(r"(?m)^\s*(?:(?:public|meta)\s+)?import\s", body)
result = ("".join(hdr) + body).encode()
check_sha(result, "1d99b86bf6301ec54966de1c09c4b15c691f72a422d457cdb27e3bb37a379778")
sys.stdout.buffer.write(result)
