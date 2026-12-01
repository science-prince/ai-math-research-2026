#!/usr/bin/env bash
# Clean Linux/macOS reproduction. On the shared Windows host use the mutex runner.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
sha256sum --check source-hashes.sha256
lake exe cache get
lake build OMAReductions.R_Erdos366_erdos_366_R1_H1_R1
lake env lean -j 1 -M 12000 Proof.lean 2>&1 | tee verification/reproduced.log
conda run -n selfcontrol python scripts/audit_log.py verification/reproduced.log \
  > verification/reproduced-verdict.json
