"""Check the precise source identity and excerpt boundary of the official input."""
import hashlib
from pathlib import Path
import sys

def git_blob(b):return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
files={
    'statements/oeis-a335898.lean':'6ca0e45b1775d9f50f52b2b1efc5fd812fd6ba32',
    'reductions/oeis-a335898.R1.lean':'aa8e10b290a141dfc21b726829a4900ba23410f9',
    'reductions/oeis-a335898.R1.H1.R1.lean':'a9fd9ac569d7beabe5bea23d3652410a1e07bf74',
}
want=[]
src=Path(sys.argv[1]); out=Path(__file__).resolve().parent
for file,expected in files.items():
    b=(src/file).read_bytes()
    h=git_blob(b);assert h==expected,(file,h)
    print('verified official blob',h,file)
    want.append(b)
root=want[1].split(b'\n',1)[1].split(b'\ntheorem child_pos ',1)[0]+b'\nend BookerAlkan\n'
band=want[2].split(b'\n',1)[1].split(b'\ntheorem full_window ',1)[0]+b'\nend OMA.R_oeis_a335898_R1_H1_R1\n'
prefix=b'import OMAStatements.S_oeis_a335898\n'+root+band
data=(out/'OfficialDyadicPrefix.lean').read_bytes()
assert data.startswith(prefix)
assert data[len(prefix):].strip().startswith(b'/-!') and data[len(prefix):].strip().endswith(b'-/')
assert data[len(prefix):].strip().count(b'/-!')==1
print('EXIT0 literal official recurrence/basic and extend/bands/envelope prefixes')
