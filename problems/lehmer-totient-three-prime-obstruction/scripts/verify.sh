#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum --check proof.sha256
mkdir -p verification
cat Proof.lean Guard.lean > verification/CI-Audit.lean
lake env lean -j1 -DmaxHeartbeats=800000 verification/CI-Audit.lean 2>&1 | tee verification/ci-audit.log
node scripts/audit.mjs
