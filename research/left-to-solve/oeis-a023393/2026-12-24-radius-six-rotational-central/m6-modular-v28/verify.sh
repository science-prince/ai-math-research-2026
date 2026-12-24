#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
lean=$(realpath "$1")
export LEAN_PATH="$root:${LEAN_PATH:-}"
for f in "$root/GraphlessM6/Base.lean" "$root"/GraphlessM6/P[0-9][0-9][0-9].lean "$root/GraphlessM6/Merge.lean"; do
  printf 'verify %s\n' "$(basename "$f")"
  timeout 300 "$lean" --root="$root" --threads=1 --memory=3000 -DElab.async=false --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "${f%.lean}.olean" "$f"
done
