#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean TrailVoltage.lean
python3 verify.py
