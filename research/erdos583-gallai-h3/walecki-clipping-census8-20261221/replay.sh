#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean_bin="$(command -v "${LEAN_BIN:-lean}")"
lean_bin="$(realpath "$lean_bin")"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
"$lean_bin" --version
for f in WaleckiCore StarRows StarCover StarTheorem; do
  "$lean_bin" -o "$tmp/$f.olean" "$f.lean"
done
python3 verify.py
