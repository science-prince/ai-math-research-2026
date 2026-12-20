#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
g++ -std=c++20 -O3 -Wall -Wextra frontier.cpp -o "$out/frontier"
g++ -std=c++20 -O3 -Wall -Wextra ap4_rankmap.cpp -o "$out/rankmap"
"$out/frontier" 13 | tee frontier13.log
"$out/rankmap" 13 | tee rankmap13.log
grep -q '^nonpruned leaves: 0 ' frontier13.log
grep -qx 'survivors: 0' rankmap13.log
"$out/frontier" 14 --emit > frontier14.log
"$out/rankmap" 14 --emit > rankmap14.log
python3 certify_spaces.py | tee classification.log
python3 order_audit.py | tee order_audit.log
if [[ -n "${LEAN_BIN:-}" ]] || command -v lean >/dev/null ; then
  "${LEAN_BIN:-lean}" MagicBridge.lean | tee lean.log
fi
