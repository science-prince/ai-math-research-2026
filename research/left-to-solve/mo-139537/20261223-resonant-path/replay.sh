#!/bin/sh
set -eu
cd -- "$(dirname -- "$0")"
lean_bin="${1:-lean}"
sha256sum -c SHA256SUMS
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
{
  "$lean_bin" --version
  "$lean_bin" --trust=0 -DwarningAsError=true --stdin < Core.lean
} > "$tmp/LEAN.log"
python3 -I -B replay.py > "$tmp/REPLAY.log"
diff -u LEAN.log "$tmp/LEAN.log"
diff -u REPLAY.log "$tmp/REPLAY.log"
printf '%s\n' VERIFIED_REPLAY_MATCHES
