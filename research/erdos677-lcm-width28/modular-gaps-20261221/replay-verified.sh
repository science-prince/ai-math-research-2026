#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
LEAN="$(realpath "$(command -v "${LEAN_BIN:-lean}")")"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
python3 verify.py
cat Core.lean > "$t/Replay.lean"
python3 generate_lean.py 5 16 >> "$t/Replay.lean"
"$LEAN" "$t/Replay.lean"
cat Core.lean > "$t/Replay18.lean"
python3 generate_lean.py 18 18 >> "$t/Replay18.lean"
"$LEAN" "$t/Replay18.lean"
