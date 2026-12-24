#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LC_ALL=C

sha256sum --check SHA256SUMS
lean_bin="${LEAN_BIN:-lean}"
lean_version="$("$lean_bin" --version)"
if [[ "$lean_version" != *"version 4.33.1,"* || "$lean_version" != *819816b2e0a3bf405af45ae5c7af2491d8f5bee6* ]]; then
  printf 'Pinned Lean 4.33.1 / 819816b2 required, got: %s\n' "$lean_version" >&2
  exit 1
fi
lean_out="$("$lean_bin" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean)"
printf '%s\n' "$lean_out" | diff -u LEAN.log -
replay_out="$(python3 -I -B - < replay.py)"
printf '%s\n' "$replay_out" | diff -u REPLAY.log -
printf 'Verified pinned Lean declarations and exact independent replay.\n'
