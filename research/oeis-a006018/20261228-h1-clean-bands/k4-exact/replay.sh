#!/usr/bin/env bash
set -euo pipefail
# Run from the directory of these exact source modules using Lean 4.33.1.
LEAN=${1:?provide an absolute path to the pinned Lean executable}
export LEAN_PATH="$PWD"
for m in W9Engine W9States W9Block{00..12}; do
  "$LEAN" --trust=0 -DwarningAsError=true -j1 -M1550 -o "$m.olean" "$m.lean"
done
for m in W9Semantics W9Join W9Exact; do
  "$LEAN" --trust=0 -DwarningAsError=true -j1 -M3500 -o "$m.olean" "$m.lean"
done
