from runpy import run_path
from pathlib import Path
from itertools import combinations
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
 K=run_path(str(Path(__file__).parent/'verify.py'))
globals().update({n:K[n] for n in ['M','X','Y','V','B','B5','G','R5','core','yst','lift','orbit','mask','points','anchors','cycles','Xm']})
Xrep=sorted({min(o) for v in combinations(sorted(X),5) if len(o:=orbit(mask(v)))==9})
rr=M['triple'][0]
yrep=[m for f,m in rr if f>=4];xrep=[(f,m) for f,m in rr if f<4]
N=core|yst|lift(yrep)
assert len(N)==818
print(len(N));print(*sorted(N));print(*Xrep)
for g in G:print(*g)
print(*(m for f,m in xrep))
