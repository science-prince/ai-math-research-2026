#!/usr/bin/env bash
# Run on Linux with lake env bash verify.sh inside the problem directory.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LC_ALL=C
sha256sum -c SHA256SUMS
work="$PWD/.verify"
mkdir -p "$work/OMAStatements"
rev=75fdddd41954a6a56f0435bb98f3950a2d11dee1
fetch_pinned() {
  local path=$1 dest=$2 sha=$3
  if [[ ! -s "$dest" ]]; then
    curl -fsSL --retry 3 --max-time 90 "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$rev/$path" -o "$dest.part"
    printf '%s  %s\n' "$sha" "$dest.part" | sha256sum -c -
    mv -- "$dest.part" "$dest"
  fi
  printf '%s  %s\n' "$sha" "$dest" | sha256sum -c -
}
stmt=OMAStatements/S_oeis_a005809
proof=oeis-a005809.R3.lean
fetch_pinned statements/oeis-a005809.lean "$work/$stmt.lean" 77073c451415eafcb06c71bc77a81b6158e3c4522369082f64bcb164f7e3b218
fetch_pinned tools/oma_guard.lean "$work/oma_guard.lean" 026b6e1bdd86b2653ee7ab580fd74037478e3eadae20ccc4942900ce3b9e2d8f
{
  head -n 1 "$proof"
  tail -n +2 "$work/oma_guard.lean"
  printf '\n'
  tail -n +2 "$proof"
  printf '\n'
  cat audit.lean.inc
} > "$work/Audit_v1.lean"
printf '%s  %s\n' 6696f5b927870e87c84d8eefcf8094ae629c0107a1e1429199d967574a6ac17c "$work/Audit_v1.lean" | sha256sum -c -
if [[ ${1:-} == --prepare ]]; then exit 0; fi
export LEAN_PATH="$work:$LEAN_PATH"
lean --version | grep -F 'version 4.33.1'
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false)
lean -R "$work" "${strict[@]}" -o "$work/$stmt.olean" "$work/$stmt.lean"
lean -R "$work" "${strict[@]}" --json "$work/Audit_v1.lean" > "$work/result.jsonl"
jq -se 'length == 11 and all(.[]; .severity == "information")' "$work/result.jsonl"
jq -r '.data' lean.jsonl | sort > "$work/expected"
jq -r '.data' "$work/result.jsonl" | sort > "$work/actual"
diff -u "$work/expected" "$work/actual"
grep -Fx 'OMA guard: ok' "$work/actual"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$work/actual")" = 9
cat "$work/actual"
