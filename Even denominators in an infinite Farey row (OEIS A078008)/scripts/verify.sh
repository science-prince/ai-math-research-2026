#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
rev=5c8c34c1e53a0fe083bb50bd3a3e9a78865035e9
proof=proofs/oeis-a078008.lean
stmt=.lake/source/OMAStatements/S_oeis_a078008.lean
guard=.lake/oma_guard.lean
mkdir -p .lake/source/OMAStatements
get_source() {
  if [[ -n "${OMA_CHECKOUT:-}" ]]; then
    git -C "$OMA_CHECKOUT" show "$rev:$1" > "$2"
  else
    curl -fsSL --retry 2 --max-time 60 "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$rev/$1" -o "$2"
  fi
}
get_source statements/oeis-a078008.lean "$stmt"
get_source tools/oma_guard.lean "$guard"
sha256sum -c verification/sources.sha256
[[ $(head -n1 "$proof") == 'import OMAStatements.S_oeis_a078008' ]]
[[ $(head -n1 "$guard") == 'import Lean' ]]
# The proof starts with a single contiguous import block. Insert the guard before its declarations.
file=.lake/FareyAudit.lean
nonce=OMA_AUDIT_$(openssl rand -hex 16)
{
  sed -n '/^import /p; /^$/q' "$proof"
  tail -n +2 "$guard"
  printf '\n\n\n'
  sed '1,/^$/d' "$proof"
  printf '\n#oma_guard proof OMA.solution @OMA.S_oeis_a078008.main\n#print "%s"\n#print axioms _root_.OMA.solution\n' "$nonce"
} > "$file"
lake build +OMAStatements.S_oeis_a078008 +Mathlib.Data.Nat.ModEq
lake env lean --json -R .lake "$file" | tee .lake/audit.jsonl
node scripts/audit.cjs "$file" .lake/audit.jsonl "$nonce"
