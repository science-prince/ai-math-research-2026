#!/usr/bin/env bash
# Run from an environment with the project's pinned Mathlib available via Lake.
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum -c SHA256SUMS
work=$(mktemp -d "$PWD/.audit.XXXXXXXX")
module=OMAStatements/S_mse_511378
proof=proofs/mse-511378.lean
cleanup() {
  rm -f -- "$work/$module.lean" "$work/$module.olean" "$work/Audit.lean" "$work/log"
  rmdir -- "$work/OMAStatements" "$work"
}
mkdir "$work/OMAStatements"
trap cleanup EXIT
if [[ -f "$module.lean" ]]; then
  cp -- "$module.lean" "$work/$module.lean"
else
  curl -fsSL --retry 2 --max-time 90 \
    'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/bb1fdc74075a78a9928903b15f9802b2c085048d/statements/mse-511378.lean' \
    -o "$work/$module.lean"
fi
printf '%s  %s\n' '3fc13cad38266c53f1ad41309e5047fde1741183eae8a7e0986bf899f477b56f' "$work/$module.lean" | sha256sum -c -
{
  head -n 1 "$proof"
  tail -n +2 verification/oma_guard.lean
  printf '\n\n'
  tail -n +2 "$proof"
  printf '\n'
  cat verification/after.lean
} > "$work/Audit.lean"
printf '%s  %s\n' '454857b162fb49f47c77b7b7b0cc76113dec3a7bbd1a5cb03426aa57921085d2' "$work/Audit.lean" | sha256sum -c -
if [[ "${1:-}" == --prepare ]]; then exit 0; fi
export LEAN_PATH="$work:$LEAN_PATH"
cd "$work"
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$module.olean" "$module.lean"
lean Audit.lean | tee log
grep -Fxq 'OMA guard: ok' log
for name in OMA.apery OMA.solution; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" log
done
