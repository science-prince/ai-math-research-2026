#!/usr/bin/env bash
# Run in this project's pinned Lake environment. The upstream template is kept as data.
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum -c SHA256SUMS
work=$(mktemp -d "$PWD/.audit.XXXXXXXX")
module=OMAStatements/S_mo_132087
proof=proofs/mo-132087.lean
cleanup() {
  rm -f -- "$work/$module.lean" "$work/$module.olean" "$work/Audit.lean" "$work/log"
  rmdir -- "$work/OMAStatements" "$work"
}
mkdir "$work/OMAStatements"
trap cleanup EXIT
cp -- verification/upstream/mo-132087.lean.txt "$work/$module.lean"
# The type is also checked independently against the literal proposition from the original file.
{
  head -n 1 "$proof"
  tail -n +2 verification/oma_guard.lean
  printf '\n\n'
  tail -n +2 "$proof"
  printf '\n#check @OMA.solution\n#check @OMA.S_mo_132087.main\n'
  printf 'open OMA.S_mo_132087 MeasureTheory Set in\nexample : \n'
  sed -n '/^theorem main :$/,/ := by$/{ /^theorem main :$/d; s/ := by$/ := @OMA.solution/; p; }' "$work/$module.lean"
  printf '#oma_guard proof OMA.solution @OMA.S_mo_132087.main\n'
  printf '#print "OMA_AUDIT_a394b94f9fd57a179decc499de449068"\n#print axioms _root_.OMA.solution\n'
} > "$work/Audit.lean"
printf '%s  %s\n' 'b6a33c9be3539869c1b606d2d8cbf47176569465a71a90e0c284721cc3ad047b' "$work/Audit.lean" | sha256sum -c -
if [[ "${1:-}" == --prepare ]]; then exit 0; fi
export LEAN_PATH="$work:$LEAN_PATH"
cd "$work"
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$module.olean" "$module.lean"
lean -j1 Audit.lean | tee log
grep -Fxq 'OMA guard: ok' log
grep -Fxq "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" log
