#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-}
[[ $# -le 1 && ( -z "$mode" || "$mode" == --recorded-only ) ]] || exit 2
sha256sum --check sources.sha256
expected="'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
check_axioms() { tr -d '\r' < "$1" | grep -Fx "$expected"; }
check_axioms Standalone.log
check_axioms ExactAudit.log
proof=$(tail -n +2 Candidate.lean)
[[ "$(cat Standalone.lean)" == *"$proof"* ]] || {
  printf 'The standalone wrapper does not contain the exact candidate body.\n' >&2
  exit 1
}
[[ "$mode" != --recorded-only ]] || exit 0
archive_dir=$PWD
memory_mb=${BROCARD_LEAN_MEMORY_MB:-7000}
[[ "$memory_mb" =~ ^[1-9][0-9]*$ ]] || exit 2
cd '../Brocard 猜想的大间隙障碍'
mkdir -p .lake
audit=$(mktemp "$PWD/.lake/BrocardFiniteAudit_XXXXXX.lean")
trap 'rm -f -- "$audit"' EXIT
printf 'import Lean.Util.CollectAxioms\n' > "$audit"
cat "$archive_dir/Standalone.lean" >> "$audit"
cat >> "$audit" <<'LEAN'

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← Lean.collectAxioms ``OMA.solution
  for axiomName in axioms do
    unless allowed.contains axiomName do
      throwError "unapproved axiom {axiomName} in finite Brocard solution"
LEAN
lake env lean -j 1 -M"$memory_mb" --root="$PWD/.lake" "$audit" 2>&1 | tee "$archive_dir/current-standalone.log"
check_axioms "$archive_dir/current-standalone.log"
