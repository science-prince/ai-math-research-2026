#!/usr/bin/env bash
set -u
cd "$(dirname "$0")"
source ../multicoarse/lean_env.sh
export LEAN_PATH="$PWD:$PWD/../prime-phase-middle:$PWD/../prime-phase-next:$PWD/../prime-phase:$PWD/../group120:$PWD/../prime-screen:$PWD/../prime-screen/full:$PWD/../direct-cert:$PWD/../image-memo:$PWD/../image-memo/universe:$PWD/../greedy-coarse:$LEAN_PATH"
export PATH="${L%/*}:$PATH"
if ! grep -q '^Receipt840 EXIT=0 ' timing.log || [ ! -s Receipt840.olean ]; then echo 'No verified combined final receipt yet; no independent checks started.'; exit 2; fi
n=ReceiptCubicEquation840
a=$(date +%s%N)
timeout 240s "$L" -t 0 -o "$n.olean" "$n.lean" > "$n.actual.log" 2>&1
rc=$?
printf '%s EXIT=%s NANOSEC=%s OLEAN=%s\n' "$n" "$rc" "$(( $(date +%s%N)-a ))" "$(stat -c %s "$n.olean" 2>/dev/null || echo 0)" | tee -a timing.log
[ "$rc" -eq 0 ] || exit "$rc"
grep -q "IndependentCubicEquationReceipt840.completeCubicEquation" "$n.actual.log" || exit 3
if grep -q 'sorryAx\|\berror:' "$n.actual.log"; then exit 3; fi
if [ "${1:-}" = '--fresh' ]; then
  a=$(date +%s%N)
  timeout 900s "${L%/*}/leanchecker" --fresh -v Receipt840 > KernelFresh840.actual.log 2>&1
  rc=$?
  printf 'KernelFresh840 EXIT=%s NANOSEC=%s\n' "$rc" "$(( $(date +%s%N)-a ))" | tee KernelFresh840.timing.log
  exit "$rc"
fi
