#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$(realpath "$0")")"
D=$PWD
B=$D/cm-deps
X=$B/cm-0.4.4/src/ecpp
test -x "$X"
test -s fib67-219.sieve23.cm.cert1
test ! -s fib67-219.sieve23.cm || { printf 'Certificate file present; validate instead of relaunching.\n'; exit; }
N="$(head -n1 fib67-219.sieve23.cm.cert1)"
test "${#N}" -eq 3012
export LD_LIBRARY_PATH="$B/local/lib:$B/root/usr/lib/x86_64-linux-gnu"
export CM_ECPP_TMPDIR="$D/cm-cache"
ulimit -v 2950000
nice -n 12 timeout "${1:-1800}" stdbuf -oL "$X" -n "$N" \
  -f "$D/fib67-219.sieve23.cm" -v 2>&1 | tee -a CM-capped.log
