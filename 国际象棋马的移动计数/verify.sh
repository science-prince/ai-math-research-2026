#!/usr/bin/env bash
# Run under lake env in a Linux checkout with the pinned Mathlib cache.
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum --check SHA256SUMS
work=$(mktemp -d)
trap 'rm -f -- "$work/OMAStatements/S_oeis_a180319.lean" "$work/OMAStatements/S_oeis_a180319.olean" "$work/Audit.lean" "$work/log" && rmdir -- "$work/OMAStatements" "$work"' EXIT
mkdir -p "$work/OMAStatements"
module="$work/OMAStatements/S_oeis_a180319"
rev=e38a7ba11e81c59ff3a75cb8cc101a128149c4f7
url="https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$rev/statements/oeis-a180319.lean"
if [[ -n "${OMA_STATEMENT:-}" ]]; then
  cp -- "$OMA_STATEMENT" "$module.lean"
else
  curl -fsSL --retry 3 --retry-delay 60 --max-time 60 "$url" -o "$module.lean"
fi
printf '%s  %s\n' feb98816dc48c00d1c5b3e5eb98227781f0844b4bbd67993737107056dc2029c "$module.lean" | sha256sum --check -
export LEAN_PATH="$work:$LEAN_PATH"
lean -R "$work" -o "$module.olean" "$module.lean"
cat proofs/oeis-a180319.lean verification/ExactAudit.txt > "$work/Audit.lean"
lean -R "$work" "$work/Audit.lean" | tee "$work/log"
grep -Fx "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/log"
