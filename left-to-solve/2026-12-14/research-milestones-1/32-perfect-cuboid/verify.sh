#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
L="${L:-lean}"
"$L" --version
"$L" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o PerfectCuboidBound.olean PerfectCuboidBound.lean
