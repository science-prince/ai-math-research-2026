#!/usr/bin/env bash
# In a clean Linux checkout run with lake env bash verify.sh.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LC_ALL=C
sha256sum -c SHA256SUMS
work="$PWD/.verify"
mkdir -p "$work/OMAStatements"
rev=75fdddd41954a6a56f0435bb98f3950a2d11dee1
fetch_pinned() {
  local remote=$1 dest=$2 digest=$3
  if [[ ! -s "$dest" ]]; then
    curl -fsSL --retry 2 --max-time 90 "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$rev/$remote" -o "$dest.part"
    printf '%s  %s\n' "$digest" "$dest.part" | sha256sum -c -
    mv -- "$dest.part" "$dest"
  fi
  printf '%s  %s\n' "$digest" "$dest" | sha256sum -c -
}
s=OMAStatements/S_oeis_a020495
proof=reductions/oeis-a020495.R1.lean
fetch_pinned statements/oeis-a020495.lean "$work/$s.lean" 6b11887ebe8fbf7c4c437c1543a7e5e055394d6e62bb0b3716e513cd5b66ef52
fetch_pinned tools/oma_guard.lean "$work/oma_guard.lean" 026b6e1bdd86b2653ee7ab580fd74037478e3eadae20ccc4942900ce3b9e2d8f
name=OMASubmission_d51bc3e41e42
{
  head -n 1 "$proof"
  tail -n +2 "$work/oma_guard.lean"
  printf '\n\n'
  tail -n +2 "$proof"
  printf '\n'
  cat audit.lean.inc
} > "$work/$name.lean"
printf '%s  %s\n' 6fdd3f7885e5d92d34b988e1449745e47da94503809bf92b55e49bbc5bcb403b "$work/$name.lean" | sha256sum -c -
if [[ ${1:-} == --prepare ]]; then exit 0; fi
export LEAN_PATH="$work:$LEAN_PATH"
lean --version | grep -F 'version 4.33.1'
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false)
lean -R "$work" "${strict[@]}" -o "$work/$s.olean" "$work/$s.lean"
lean -R "$work" --json "${strict[@]}" "$work/$name.lean" > "$work/result.jsonl"
jq -se 'length == 21 and all(.[]; .severity == "information")' "$work/result.jsonl"
for log in "logs/$name.jsonl" "$work/result.jsonl"; do
  jq -r '.data' "$log" | sort > "$work/$(basename "$log").messages"
done
diff -u "$work/$name.jsonl.messages" "$work/result.jsonl.messages"
grep -Fx 'OMA guard: ok' "$work/result.jsonl.messages"
cat "$work/result.jsonl.messages"
