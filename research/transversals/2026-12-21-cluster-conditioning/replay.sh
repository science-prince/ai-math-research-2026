#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
"${LEAN_BIN:-lean}" --version
"${LEAN_BIN:-lean}" ClusterDeletion.lean
python3 -B verify.py
