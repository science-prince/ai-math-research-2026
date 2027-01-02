#!/usr/bin/env bash
set -euo pipefail
sha256sum -c <(grep '  rt13.mckay.txt.gz$' REGENERATED_SHA256SUMS.txt)
g++ -O3 -Wall -Wextra pack_regular13.cc -o pack_regular13
g++ -O3 -std=c++20 -Wall -Wextra verify_regular13.cc -o verify_regular13
set +e
{ gzip -dc rt13.mckay.txt.gz | ./pack_regular13 0 1495297 12000 all.witness; rc=$?; echo ACTUAL_EXIT=$rc; test "$rc" = 4; } > all.actual.log
ok=$?
set -e
test "$ok" = 0
python3 - <<'PY'
from pathlib import Path
import shutil
src=Path('all.witness')
assert src.stat().st_size==54*1495297
shutil.copyfile(src,'combined.witness')
with open('combined.witness','r+b') as p:
    for ln in Path('hard-patch.tsv').read_text().splitlines():
        i,B=ln.split(); pos=54*int(i); v=bytes.fromhex(B)
        assert len(v)==54
        p.seek(pos)
        assert p.read(1)[0] in (0,3)
        p.seek(pos);p.write(v)
PY
sha256sum -c REGENERATED_SHA256SUMS.txt
gzip -dc rt13.mckay.txt.gz | ./verify_regular13 combined.witness 1495297 > verify-all.actual.log
echo ACTUAL_EXIT=0 >> verify-all.actual.log
python3 verify_upper_structural.py
