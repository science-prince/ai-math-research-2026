#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
python3 verify.py > "$tmp/exact"
lean Hinge.lean > "$tmp/lean"
diff -u EXACT-REPLAY.log "$tmp/exact"
diff -u LEAN-REPLAY.log "$tmp/lean"
cat "$tmp/exact" "$tmp/lean"
