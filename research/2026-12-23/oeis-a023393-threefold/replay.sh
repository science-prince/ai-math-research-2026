#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum -c SHA256SUMS
LEAN_EXE="${LEAN:-lean}"
"$LEAN_EXE" --version
"$LEAN_EXE" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean
python3 -I -B replay.py Core.lean
