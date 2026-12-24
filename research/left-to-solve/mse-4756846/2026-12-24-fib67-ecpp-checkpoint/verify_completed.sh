#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$(realpath "$0")")"
D=$PWD
R="$(dirname "$D")"
BASE=fib67-219.sieve23.cm
test -s "$BASE"
WIDTH="${BLOCK_WIDTH:-32}"
export PYTHONDONTWRITEBYTECODE=1
test -x ./trace-edges || nice -n 12 g++ -O2 trace_edges.cpp -lgmpxx -lgmp -o trace-edges
# Verify the certificate produced locally by CM, and use independent GMP blocks below.
printf 'default(nbthreads,1);\nc=read("%s");\nprint("PARI_CERT_OK=",primecertisvalid(c));\nquit\n' "$BASE" |
  nice -n 12 pari-gp/usr/bin/gp -q -f -s 268435456 > Target-pari.log
grep -Fx PARI_CERT_OK=1 Target-pari.log
python - <<'PY' | nice -n 12 ./trace-edges "$WIDTH" > Target.trace
import json
from verify import load_rows,next_prime,target,make_terminal,check_terminal
from pathlib import Path
rows=load_rows(Path('fib67-219.sieve23.cm'))
assert rows[0][0]==target()
for i,row in enumerate(rows):
    q=next_prime(row)
    if i+1<len(rows): assert q==rows[i+1][0]
last=next_prime(rows[-1]); assert last.bit_length()<=64
cert=make_terminal(last)
check_terminal(last,cert)
Path("target.term.json").write_text(json.dumps(cert,sort_keys=True,indent=2)+"\n")
for n,t,s,a,(x,y) in rows: print(n,t,s,a,x,y)
PY
python render_blocks.py "$BASE" Target.trace target.term.json --exact > Target.lean
export LEAN_PATH="$(cat "$R/20261224-exact-local-import/path.txt")"
nice -n 10 "$R/toolchain/lean-4.33.1-linux/bin/lean" --trust=0 --threads=1 Target.lean > Target-strict.log 2>&1
grep "Fib67Check.targetPrime.*\\[propext, Classical.choice, Quot.sound\\]" Target-strict.log
