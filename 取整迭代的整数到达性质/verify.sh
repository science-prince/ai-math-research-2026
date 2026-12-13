#!/usr/bin/env bash
# In a clean Linux checkout run with lake env bash verify.sh.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LC_ALL=C
sha256sum -c SHA256SUMS
work="$PWD/.verify"
mkdir -p "$work/OMAStatements" "$work/OMAReductions"
rev=57889e416bae2215a96fde189ed823321b3e04f6
fetch_pinned() {
  local remote=$1 dest=$2 digest=$3
  if [[ ! -s "$dest" ]]; then
    curl -fsSL --retry 2 --max-time 90 "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$rev/$remote" -o "$dest.part"
    printf '%s  %s\n' "$digest" "$dest.part" | sha256sum -c -
    mv -- "$dest.part" "$dest"
  fi
  printf '%s  %s\n' "$digest" "$dest" | sha256sum -c -
}
s=OMAStatements/S_oeis_a083514
r=OMAReductions/R_oeis_a083514_R1
proof=reductions/oeis-a083514.R1.H1.R2.lean
fetch_pinned statements/oeis-a083514.lean "$work/$s.lean" 517347309361ba01895cd5d1061cdcdd5518a65f12c0991593b33ce47d06c5b9
fetch_pinned reductions/oeis-a083514.R1.lean "$work/$r.lean" a293ff7a6f387314dad9238d6d301d61ded3f8cc8789f48ce5be2aabf8975181
fetch_pinned tools/oma_guard.lean "$work/oma_guard.lean" 026b6e1bdd86b2653ee7ab580fd74037478e3eadae20ccc4942900ce3b9e2d8f
name=OMASubmission_18653fe798b7
{
  head -n 1 "$proof"
  tail -n +2 "$work/oma_guard.lean"
  printf '\n\n'
  tail -n +2 "$proof"
  printf '\n'
  cat audit.lean.inc
} > "$work/$name.lean"
printf '%s  %s\n' 2e1512358ac099383a84e7ff2587dbea22cf3401ac1a2285f5e688f420a82f9e "$work/$name.lean" | sha256sum -c -
if [[ ${1:-} == --prepare ]]; then exit 0; fi
export LEAN_PATH="$work:$LEAN_PATH"
lean --version | grep -F 'version 4.33.1'
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false)
lean -R "$work" "${strict[@]}" -o "$work/$s.olean" "$work/$s.lean"
lean -R "$work" -o "$work/$r.olean" "$work/$r.lean"
lean -R "$work" --json "${strict[@]}" "$work/$name.lean" > "$work/result.jsonl"
jq -se 'length == 15 and all(.[]; .severity == "information")' "$work/result.jsonl"
for log in "logs/$name.jsonl" "$work/result.jsonl"; do
  jq -r '.data' "$log" | sort > "$work/$(basename "$log").messages"
done
diff -u "$work/$name.jsonl.messages" "$work/result.jsonl.messages"
grep -Fx 'OMA guard: ok' "$work/result.jsonl.messages"
cat "$work/result.jsonl.messages"
