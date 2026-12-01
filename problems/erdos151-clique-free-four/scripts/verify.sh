#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/check_artifacts.py
if [[ "${1:-}" != --audit-only ]]; then
  python3 scripts/build_kernel.py
fi
lake env lean -j1 -M12000 -DautoImplicit=false -DrelaxedAutoImplicit=false scripts/Audit.lean | tee verification/axioms.log
python3 scripts/check_artifacts.py --axioms verification/axioms.log
