#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean DefectBudget.lean
python3 verify.py
