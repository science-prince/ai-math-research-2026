#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lean="${1:-lean}"
audit=$("$lean" --stdin --threads=1 --trust=0 < AGMError.lean)
printf '%s\n' "$audit"
test "$(printf '%s\n' "$audit" | grep -c 'depends on axioms:')" = 25
if printf '%s\n' "$audit" | grep -E 'sorryAx|ofReduceBool|native_decide'; then exit 2; fi
python3 -B replay.py
