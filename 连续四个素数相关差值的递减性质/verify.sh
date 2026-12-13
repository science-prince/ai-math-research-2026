#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
revision=e71eb566d5be5bb73514159b6dee2faab71a330c
base="https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$revision"
mkdir -p OMAStatements .verification
fetch_checked() {
  local source=$1 file=$2 hash=$3
  if [[ ! -f "$file" ]]; then
    if [[ -f ".verification/upstream/$source" ]]; then
      cp -- ".verification/upstream/$source" "$file.part"
    else
      curl --fail --silent --show-error --location --max-time 100 "$base/$source" --output "$file.part"
    fi
    printf '%s  %s\n' "$hash" "$file.part" | sha256sum --check -
    mv -- "$file.part" "$file"
  fi
  printf '%s  %s\n' "$hash" "$file" | sha256sum --check -
}
sha256sum --check SHA256SUMS
fetch_checked statements/oeis-a096380.lean OMAStatements/S_oeis_a096380.lean 50812ef837ecf44462e16a0bac9c23d45d5738b838907b0db09e19eca8d59cbc
fetch_checked tools/oma_guard.lean .verification/oma_guard.lean 026b6e1bdd86b2653ee7ab580fd74037478e3eadae20ccc4942900ce3b9e2d8f
node verify.mjs prepare
node verify.mjs replay
if [[ ${1:-} == --prepare ]]; then exit 0; fi
if [[ ${1:-} != --audit-only ]]; then
  lake exe cache get
  lake build OMAStatements
fi
lake env lean --json -DautoImplicit=false -DrelaxedAutoImplicit=false Audit.lean | tee .verification/messages.jsonl
node verify.mjs check
