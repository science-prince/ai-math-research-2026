#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
lean_bin="${1:-lean}"
sha256sum -c SHA256SUMS
version="$("$lean_bin" --version)"
[[ "$version" == *"version 4.33.1"* && "$version" == *"819816b2e0a3bf405af45ae5c7af2491d8f5bee6"* ]]
core_out="$("$lean_bin" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean)"
diff -u LEAN.log <(printf '%s\n' "$core_out")
python_out="$(python3 -I -B - < replay.py)"
diff -u REPLAY.log <(printf '%s\n' "$python_out")
printf '%s\n' 'Replay: Lean and independent Python both matched.'
