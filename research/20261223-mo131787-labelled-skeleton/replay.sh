#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
sha256sum -c SHA256SUMS
LEAN="${LEAN:-lean}"
PYTHON="${PYTHON:-python3}"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
{
  "$LEAN" --version
  "$LEAN" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean
} > "$tmp/LEAN.log" 2>&1
{
  "$PYTHON" --version
  "$PYTHON" -I -B - < replay.py
} > "$tmp/REPLAY.log" 2>&1
diff -u LEAN.log "$tmp/LEAN.log"
diff -u REPLAY.log "$tmp/REPLAY.log"
