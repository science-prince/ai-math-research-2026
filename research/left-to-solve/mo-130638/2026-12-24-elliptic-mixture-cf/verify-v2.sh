#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS.v2
lean="${1:-lean}"
audit=$("$lean" --stdin --threads=1 --trust=0 < AGMGeneric.lean)
printf '%s\n' "$audit"
test "$(printf '%s\n' "$audit" | grep -Ec 'depends on axioms:|does not depend on any axioms')" = 45
if printf '%s\n' "$audit" | grep -E 'sorryAx|ofReduceBool|native_decide'; then exit 2; fi
python3 -B replay2.py
