#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p verification
sha256sum --check SHA256SUMS
lake build Proof
lake env lean ExactAudit.lean 2>&1 | tee verification/ci-axioms.log
awk '
/depends on axioms:/ {
  n++
  sub(/^.*\[/, ""); sub(/\].*$/, "")
  split($0, items, ",")
  for (i in items) {
    gsub(/^[[:space:]]+|[[:space:]]+$/, "", items[i])
    if (items[i] != "propext" && items[i] != "Classical.choice" && items[i] != "Quot.sound") bad=1
  }
}
/does not depend on any axioms/ {n++}
END {if (bad || n != 7) exit 1}
' verification/ci-axioms.log
