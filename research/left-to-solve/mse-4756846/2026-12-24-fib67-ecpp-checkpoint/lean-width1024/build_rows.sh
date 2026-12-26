#!/usr/bin/env bash
set -euo pipefail
D="$(realpath ../..)"
export LEAN_PATH="$PWD:$(cat "$D/20261224-exact-local-import/path.txt")"
export LEAN_NUM_THREADS=1
LO=${1:?lo}; HI=${2:?hi}; CAP=${3:-3500}
for i in Terminal $(seq -w "$HI" -1 "$LO"); do
  if [[ $i == Terminal ]]; then n=Terminal; expected=terminalPrime; else n=$(printf 'Row%03d' "$((10#$i))"); expected="edge_${n#Row}"; fi
  if [[ -s FibECPP/$n.olean ]] && grep -Eq "Fib67Check.$expected.*depends on axioms: \[propext(, Classical.choice)?(, Quot.sound)?\]" logs/$n.log 2>/dev/null ; then continue; fi
  start=$(date +%s)
  if nice -n15 timeout 300 "$D/toolchain/lean-4.33.1-linux/bin/lean" --trust=0 --threads=1 -M"$CAP" -o "FibECPP/$n.olean" "FibECPP/$n.lean" > "logs/$n.log" 2>&1; then
    grep -F "Fib67Check.$expected" "logs/$n.log" | grep -Eq 'depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]' || { echo "AUDIT FAIL $n"; exit 2; }
    echo "$n PASS $(( $(date +%s)-start ))s $(stat -c %s FibECPP/$n.olean)"
  else rc=$?; echo "$n EXIT=$rc"; tail -20 "logs/$n.log"; exit "$rc"; fi
done
