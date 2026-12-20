#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
LEAN="$(realpath "$(command -v "$1")")"
"$LEAN" --version
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
"$LEAN" -o "$t/FourParts.olean" FourParts.lean
LEAN_PATH="$t" "$LEAN" EqualityPattern.lean
python3 -B verify.py
