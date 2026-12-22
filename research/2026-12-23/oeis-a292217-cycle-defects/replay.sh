#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean_bin="${1:-lean}"
sha256sum -c SHA256SUMS
version="$("$lean_bin" --version)"
printf '%s\n' "$version"
grep -Fq 'version 4.33.1,' <<< "$version"
grep -Fq 'commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6,' <<< "$version"
test "$(grep -c "^'AliquotFaults\." LEAN.log)" = 32
if grep -Evq "^'AliquotFaults\.[[:alnum:]_]+(' does not depend on any axioms|' depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$" LEAN.log; then
  echo 'unexpected audit line' >&2
  exit 1
fi
"$lean_bin" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean | diff - LEAN.log
python3 -I -B replay.py | diff - REPLAY.log
printf '%s\n' 'Pinned Lean and independent arithmetic replay passed.'
