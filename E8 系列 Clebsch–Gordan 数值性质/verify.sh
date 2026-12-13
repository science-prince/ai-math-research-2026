#!/usr/bin/env bash
# On Linux, run lake env bash verify.sh from this directory.
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum --check SHA256SUMS
work="$PWD/.verify"
mkdir -p "$work/OMAStatements"
rev=75fdddd41954a6a56f0435bb98f3950a2d11dee1
source_root="https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$rev"
fetch_verified() {
  local src=$1 dst=$2 digest=$3
  if [[ ! -s "$dst" ]]; then
    curl -fsSL --retry 2 --max-time 90 "$source_root/$src" -o "$dst.part"
    printf '%s  %s\n' "$digest" "$dst.part" | sha256sum --check -
    mv -- "$dst.part" "$dst"
  fi
  printf '%s  %s\n' "$digest" "$dst" | sha256sum --check -
}
module="$work/OMAStatements/S_mo_130830"
fetch_verified statements/mo-130830.lean "$module.lean" 4d6a289018a31498126c7fe444536ccb32230d5352353c4e3215888e68a21a70
fetch_verified tools/oma_guard.lean "$work/guard.lean" 026b6e1bdd86b2653ee7ab580fd74037478e3eadae20ccc4942900ce3b9e2d8f
# The official guard goes immediately after the original import.
{
  head -n 1 mo-130830.lean
  tail -n +2 "$work/guard.lean"
  printf '\n\n'
  tail -n +2 mo-130830.lean
  printf '\n'
  cat audit.lean.inc
} > "$work/Audit.lean"
printf '%s  %s\n' e906fefbffde13c9d087d9739e32f9a8825e5788f86b203bb1f1f240876eb778 "$work/Audit.lean" | sha256sum --check -
if [[ "$#" == 1 && "$1" == --prepare ]]; then exit 0; fi
export LEAN_PATH="$work:$LEAN_PATH"
lean --version | grep -F 'version 4.33.1'
lean -j1 -R "$work" -o "$module.olean" "$module.lean"
lean -j1 -R "$work" --json "$work/Audit.lean" > "$work/actual.jsonl" || { cat "$work/actual.jsonl"; exit 1; }
jq -se 'length == 5 and all(.[]; .severity == "information")' "$work/actual.jsonl"
jq -r '.data' lean.jsonl | LC_ALL=C sort > "$work/expected.txt"
jq -r '.data' "$work/actual.jsonl" | LC_ALL=C sort > "$work/actual.txt"
diff -u "$work/expected.txt" "$work/actual.txt"
grep -Fx 'OMA guard: ok' "$work/actual.txt"
for thm in OMA.S_mo_130830.moment_identity OMA.S_mo_130830.square_of_moments OMA.solution; do
  grep -Fx "'$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/actual.txt"
done
