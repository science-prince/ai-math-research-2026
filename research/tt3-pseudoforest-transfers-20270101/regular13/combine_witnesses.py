"""Preserve and combine the canonical main and bounded hard replay artifacts."""
from pathlib import Path
import re,shutil,struct,sys
root=Path('.')
a=(root/'all.actual.log').read_text()
path=root/'all.witness';n=1495297
assert path.stat().st_size==n*54
F=re.search(r'^final 0 1495297 full (\d+) carousel (\d+) capped25 (\d+) missed25 (\d+) no25 (\d+)',a,re.M)
assert F and tuple(map(int,F.groups()))==(1495285,1,10,0,1)
choices={}
for line in (root/'hard-initial.txt').read_text().splitlines():
    tag,i,*_=line.split();i=int(i)
    if tag=='NO25':
        words=(root/'close24.actual.log').read_text().splitlines()[0].split()
        assert words[0]=='OK24'
        leaves=list(map(int,words[1:3]))
        ts=list(map(int,words[8:]))
        assert len(ts)==24
        rec=struct.pack('<BB26H',4,0,*ts,*leaves)
    else:
        rec=(root/'hard200k'/f'{i}.witness').read_bytes()
        assert len(rec)==54 and rec[0] in (1,3) and rec[1]==0
    choices[i]=rec
# A tiny type/packing patch is archived in addition to the full receipts.
(raw:=root/'hard-patch.tsv').write_text('\n'.join(f'{i} {r.hex()}' for i,r in sorted(choices.items()))+'\n')
shutil.copyfile(path,root/'combined.witness')
with (root/'combined.witness').open('r+b') as out:
    for i,w in choices.items():
        out.seek(i*54)
        before=out.read(54)
        assert before[0] in (0,3)
        out.seek(i*54);assert out.write(w)==54
print('EXIT0 patched',len(choices),'records')
