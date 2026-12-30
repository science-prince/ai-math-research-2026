#!/usr/bin/env python3
"""Rebuild checked stdin from the exact pinned ring/window and bands fragments."""
from pathlib import Path
import hashlib
import sys

base=Path(__file__).absolute().parent
a=(base.parent/"20261230-cubic-laurent-permutation-window"/"CubicLaurentPermutationWindow.lean").read_bytes()
b=(base/"CubicActualBandWeights.lean").read_bytes()
s=a+b"\n"+b
assert hashlib.sha256(s).hexdigest()=="258b03ce82269404a7bbf6d2a1c46b91945373fb6155b0ec2e634dfa3af6c2a4"
sys.stdout.buffer.write(s)
