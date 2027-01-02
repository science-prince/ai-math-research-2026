"""Assemble the exact public definitions/proofs needed, excluding unrelated theorems."""
from hashlib import sha1
from pathlib import Path
import sys
p=Path(__file__).resolve().parent
def blob(b):
    return sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
files=[
 (p/'pinned/OMAStatements/S_oeis_a335898.lean','6ca0e45b1775d9f50f52b2b1efc5fd812fd6ba32'),
 (p/'pinned/OMAReductions/R_oeis_a335898_R1.lean','aa8e10b290a141dfc21b726829a4900ba23410f9'),
 (p/'pinned/OMAReductions/R_oeis_a335898_R1_H1_R1.lean','a9fd9ac569d7beabe5bea23d3652410a1e07bf74'),
]
for f,h in files:
    if blob(f.read_bytes())!=h: raise SystemExit(f'official prerequisite blob mismatch: {f.name}')
root=files[1][0].read_bytes().split(b'\n',1)[1].split(b'\ntheorem child_pos ',1)[0]+b'\nend BookerAlkan\n'
band=files[2][0].read_bytes().split(b'\n',1)[1].split(b'\ntheorem full_window ',1)[0]+b'\nend OMA.R_oeis_a335898_R1_H1_R1\n'
wrap=(p/'ExactDyadicFront.lean').read_bytes().split(b'\n',2)[2]
sys.stdout.buffer.write(b'import OMAStatements.S_oeis_a335898\nimport DyadicFrontStep\n'+root+band+wrap)
