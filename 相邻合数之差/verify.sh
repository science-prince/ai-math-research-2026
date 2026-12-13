#!/usr/bin/env bash
# Run under lake env in a Linux checkout with the pinned Mathlib cache.
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum --check SHA256SUMS
work=$(mktemp -d)
trap 'rm -f -- "$work/OMAStatements/S_oeis_a073783.lean" "$work/OMAStatements/S_oeis_a073783.olean" "$work/Audit.lean" "$work/log" && rmdir -- "$work/OMAStatements" "$work"' EXIT
mkdir -p "$work/OMAStatements"
module="$work/OMAStatements/S_oeis_a073783"
rev=61c033da5aab8172008da1f0704107e7d1f86e59
url="https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$rev/statements/oeis-a073783.lean"
curl -fsSL --max-time 45 "$url" -o "$module.lean"
printf '%s  %s\n' 8716a3910b47472b2a75f638cc223e4f99f455080cc12aba307dc4797f6eeb70 "$module.lean" | sha256sum --check -
export LEAN_PATH="$work:$LEAN_PATH"
lean -R "$work" -o "$module.olean" "$module.lean"
cat proofs/oeis-a073783.lean verification/ExactAudit.lean > "$work/Audit.lean"
lean -R "$work" "$work/Audit.lean" | tee "$work/log"
grep -Fx "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/log"
