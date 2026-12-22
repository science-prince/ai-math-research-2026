#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
"$LEAN" --version | grep -F 'Lean (version 4.33.1,'
export LEAN_PATH=
"$LEAN" --threads=1 --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false Core.lean
python3 -I -B replay.py
