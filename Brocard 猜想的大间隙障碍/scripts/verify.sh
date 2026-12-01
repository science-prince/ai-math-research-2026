#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-}
case "$mode" in
  ''|--hashes-only|--recorded-only|--audit-only) ;;
  *) printf 'Usage: bash scripts/verify.sh [--hashes-only|--recorded-only|--audit-only]\n' >&2; exit 2 ;;
esac
if (( $# > 1 )); then
  printf 'Expected at most one option.\n' >&2
  exit 2
fi
sha256sum --check verification/sources.sha256
sha256sum --check verification/package.sha256
[[ "$mode" != --hashes-only ]] || exit 0
if [[ "$mode" == --recorded-only ]]; then
  while IFS= read -r source; do
    [[ -n "$source" ]] || continue
    module=${source%.lean}
    printf 'Checking preserved log: %s\n' "$module"
    awk -v require_all=0 -v allow_metadata=1 -f scripts/check-axioms.awk \
      verification/declarations.txt "verification/local/$module.log"
  done < verification/modules.txt
  awk -f scripts/check-axioms.awk verification/integration-declarations.txt \
    verification/local/AllResults.log
  awk -f scripts/check-axioms.awk verification/declarations.txt \
    verification/local/native-axioms.log
  exit 0
fi
if [[ "$mode" != --audit-only ]]; then
  lake build AllResults
fi
# Audit.lean checks collected axiom Names in Lean itself, then prints the reports.
lake env lean -j 1 scripts/Audit.lean 2>&1 | tee verification/current-axioms.log
awk -f scripts/check-axioms.awk verification/declarations.txt verification/current-axioms.log
