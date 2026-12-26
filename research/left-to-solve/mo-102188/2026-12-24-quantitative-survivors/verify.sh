#!/bin/bash
set -euo pipefail
lean="${1:-lean}"
sha256sum -c SHA256SUMS
"$lean" --version
out=$("$lean" --stdin --threads=1 --trust=0 -DautoImplicit=false -DwarningAsError=true < Markov54.lean)
printf '%s\n' "$out"
test "$(grep -c "^'Markov54\." <<< "$out")" -eq 24
if grep -E 'sorryAx|ofReduceBool|trustCompiler|native_decide|error:' <<< "$out"; then exit 1; fi
bad=$(printf '%s\n' "$out" | sed -n 's/.*depends on axioms: \[\(.*\)\]/\1/p' | tr ',' '\n' | sed 's/^ *//;s/ *$//' | grep -Ev '^(propext|Classical\.choice|Quot\.sound)$' || true)
test -z "$bad"
python3 -B replay.py
