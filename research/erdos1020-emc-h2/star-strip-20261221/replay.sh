#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean_bin="$(realpath "$(command -v "${LEAN_BIN:-lean}")")"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
"$lean_bin" --version
python3 generate.py --verify
"$lean_bin" -o "$tmp/RatioCore.olean" RatioCore.lean
for f in certificate/Anchors*.lean; do
  "$lean_bin" -o "$tmp/$(basename "${f%.lean}").olean" "$f"
done
echo '26 anchor modules checked'
"$lean_bin" -o "$tmp/RatioAll.olean" certificate/RatioAll.lean
"$lean_bin" -o "$tmp/Binomial.olean" Binomial.lean
"$lean_bin" -o "$tmp/RankInduction.olean" RankInduction.lean
"$lean_bin" -o "$tmp/Scope.olean" Scope.lean
python3 verify_math.py
