#!/usr/bin/env python3
"""Reconstruct one actual EXIT124 run, not a verified centered norm/arch module.

Given a detached repository checkout at 1e4ab3e79a0850527b90daeceb2facf61c34e003
and the exact Cubic645NormInterface.lean from 55c7677a7e0bed21344da7bd62626b3c1d5eb9fb:
 python3 replay_centered_joint_v1.py OLD_CHECKOUT NORM_INTERFACE_LEAN | lean --threads=1 --stdin
"""
import hashlib
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]) / "research" / "mse-3202090"
quant = Path(sys.argv[2]).read_text(encoding="utf-8")
here = Path(__file__).resolve().parent.parent

def read(folder, name):
    return (root / folder / name).read_text(encoding="utf-8")
def check(data, expected):
    assert hashlib.sha256(data.encode()).hexdigest() == expected

arch = subprocess.check_output([sys.executable,
    str(root / "20261230-cubic-canonical-arch-majorant-lean" / "replay.py")]).decode()
check(arch, "72b4b3a2ba6aa39c4905c0bea9f506312bff7c5550314df0c04e6d910eda4627")
check(quant, "53b37bc5ded1cded1581a50451cbd9a0233d26c4beab8fcab8eca736eb6d3f09")

order = read("20261230-cubic-order-lean-core", "CubicOrderCore.lean")
mon = read("20261230-cubic-determinant-monomial-norm", "CubicDeterminantMonomialNorm.lean")
base = arch + "\n" + order + "\nnamespace CubicOrderCore\n" + mon[mon.index("section ConjugateBridge\n"):]
cn = read("20261230-cubic-canonical-norm-lean", "CubicCanonicalNorm.lean")
i = cn.index("section DeterminantOrientation")
sk = cn.index("theorem numeric_det_equals_canonical_expansion", i)
e = cn.index("\nend DeterminantOrientation", sk)
base += cn[:i] + "section DeterminantOrientation\n\nvariable {F : Type} [Field F]\n\n"
base += cn[sk:e] + "\nend DeterminantOrientation\nend CubicCanonicalNorm\n"
same = "20261230-cubic-same-actual-minor-norm-lean"
for n in ("CubicActualRootValues", "CubicSameActualMinor", "CubicCenterNormCancellation", "CubicConcreteLogAlgebra"):
    base += "\n"+read(same,n+".lean")+"\n"
base += read("20261230-cubic-exact-centered-norm-lean","CubicClosedNormLink.lean")

imports = re.compile(r"(?m)^import [A-Za-z][A-Za-z0-9_.]*(?:[ \t]*)\n")
base = "".join(dict.fromkeys(imports.findall(base))) + imports.sub("",base)
def strip(s):
    return re.sub(r"(?m)^import [^\n]*\n","",s)
paths = ["Cubic645QuantileLaurentNorm.lean","drafts/Cubic645CenteredNorm.DRAFT.lean.txt",
         "drafts/Cubic645JointArch.DRAFT.lean.txt"]
result = "\n".join([base,strip(quant)] + [strip((here/p).read_text(encoding="utf-8")) for p in paths])
check(result,"abe551df9f9499e4781285521f7f9966bf2b2c055efb0f7b6fc3adf7dec6304d")
sys.stdout.buffer.write(result.encode())
