#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
lean_bin="$(realpath -- "$(command -v "${1:-${LEAN_BIN:-lean}}")")"
stage="$(mktemp -d)"
trap 'rm -rf -- "$stage"' EXIT
cd -- "$here"
"$lean_bin" --version
python3 gen_dense.py | cmp - Dense4.lean
python3 gen_assembly.py | cmp - Assembly.lean
echo '[PASS] generated sources match, byte for byte'
mods=(Average PairMoment Product FourParts Dense4 Assembly Count Graph Choice)
for module in "${mods[@]}"; do cp -- "$module.lean" "$stage/"; done
cd -- "$stage"
export LEAN_PATH="$stage"
for module in "${mods[@]}"; do
  "$lean_bin" -o "$module.olean" "$module.lean"
  printf '[PASS] %s.lean\n' "$module"
done
