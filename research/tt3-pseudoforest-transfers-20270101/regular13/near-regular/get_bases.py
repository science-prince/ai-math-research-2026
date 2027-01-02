"""Extract precisely the eleven non-full regular classes from immutable witnesses."""
from pathlib import Path
import gzip,struct,sys
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path('..')
assert p.joinpath('combined.witness').stat().st_size==1495297*54
du={int(line.split()[0]): int(line.split()[2])
    for line in p.joinpath('exact-duals.tsv').read_text().splitlines()}
assert len(du)==10
rows=[]
with gzip.open(p/'rt13.mckay.txt.gz','rt') as f, p.joinpath('combined.witness').open('rb') as w:
    for i,line in enumerate(f):
        rec=w.read(54);assert len(rec)==54
        code=rec[0]
        if code==1:continue
        n={2:25,3:25,4:24}[code]
        assert (i not in du)==(code==2)
        if i in du:assert du[i]==n
        ts=struct.unpack('<26H',rec[2:])[:n]
        rows.append(f'{i} {n} {line.strip()} '+' '.join(map(str,ts)))
assert len(rows)==11
Path('exceptional-bases.dat').write_text('\n'.join(rows)+'\n')
print('EXIT0',len(rows),'exceptional regular catalogue classes extracted')
