#!/usr/bin/env bash
# Run under lake env on Linux. --recorded checks the archived evidence offline.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LC_ALL=C.UTF-8
sha256sum -c SHA256SUMS
src=reductions/oeis-a174989.R1.lean
v=verification
work=$(mktemp -d "$PWD/.audit.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
raw=https://raw.githubusercontent.com/lefttosolve2/open-math-agents/75fdddd41954a6a56f0435bb98f3950a2d11dee1
[[ $(head -n 1 "$src") == 'import OMAStatements.S_oeis_a174989' ]]
[[ $(head -n 1 "$v/oma_guard.lean") == 'import Lean' ]]
if grep -Ew 'axiom|sorry|sorryAx|unsafe|admit|opaque|native_decide|implemented_by|extern' "$src"; then exit 1; fi
{
  head -n 1 "$src"
  tail -n +2 "$v/oma_guard.lean"
  printf '\n'
  tail -n +2 "$src"
  printf '\n'
  cat "$v/Suffix.lean.txt"
} > "$work/Audit.lean"
(cd "$work" && sha256sum -c -) < "$v/generated.sha256"
node "$v/check.mjs" "$v/reduction.jsonl"
if [[ ${1:-} == --recorded ]]; then exit 0; fi
[[ $# -le 1 ]]
mkdir -p "$work/OMAStatements"
module=OMAStatements/S_oeis_a174989
if [[ $# == 1 ]]; then
  cp -- "$1" "$work/$module.lean"
else
  curl -fsSL --max-time 75 "$raw/statements/oeis-a174989.lean" -o "$work/$module.lean"
fi
printf '%s  %s\n' ee0ddbc1bea88b7e7a1c1c0764bca5a12169a55029c12d402854ebdc834caa9e "$work/$module.lean" | sha256sum -c -
export LEAN_PATH="$work:$LEAN_PATH"
opts=(-j1 -DautoImplicit=false -DrelaxedAutoImplicit=false)
lean -R "$work" "${opts[@]}" -o "$work/$module.olean" "$work/$module.lean"
lean -R "$work" "${opts[@]}" --json "$work/Audit.lean" | tee "$work/reduction.jsonl"
node "$v/check.mjs" "$work/reduction.jsonl"
