#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c SHA256SUMS
export LEAN_NUM_THREADS=1
work="$PWD/.lake/a177198"
mkdir -p "$work/OMAStatements" verification
cp upstream/statement.lean.txt "$work/OMAStatements/S_oeis_a177198.lean"
proof=proofs/oeis-a177198.lean
test "$(head -n1 "$proof")" = 'import OMAStatements.S_oeis_a177198'
test "$(head -n1 upstream/oma_guard.lean.txt)" = 'import Lean'
{
  head -n1 "$proof"
  tail -n+2 upstream/oma_guard.lean.txt
  echo
  tail -n+2 "$proof"
  echo
  echo '#oma_guard proof OMA.solution @OMA.S_oeis_a177198.main'
  echo '#print axioms _root_.OMA.solution'
} > "$work/Audit.lean"
lake env lean --version | grep -F 'version 4.33.1'
lake env lean -j1 --root="$work" -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -o "$work/OMAStatements/S_oeis_a177198.olean" "$work/OMAStatements/S_oeis_a177198.lean"
log=verification/current-axioms.log
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"
  exec lean -j1 --root="$1" "$1/Audit.lean"' check "$work" | tee "$log"
grep -Fx 'OMA guard: ok' "$log"
grep -Fx "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" "$log"
if grep -Eq 'sorryAx|declaration uses .*sorry' "$log"; then exit 1; fi
