#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
LEAN="$(realpath "$(command -v "${LEAN_BIN:-lean}")")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
"$LEAN" --version
python3 -B verify.py
"$LEAN" ReflectionRigidity.lean
python3 -B generate_lean.py > "$tmp/Rows.lean"
"$LEAN" "$tmp/Rows.lean"
