#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
"$LEAN" --version | grep -q 'version 4.33.1'
cmp REPLAY.log <(python3 -I -B replay.py)
cmp INDEPENDENT.log <(python3 -I -B independent.py)
cmp LEAN-GRAPH.log <("$LEAN" --threads=1 --trust=0 -DwarningAsError=true TriangleTransversal628.lean)
cmp LEAN-CENSUS.log <("$LEAN" --threads=1 --trust=0 -DwarningAsError=true FiveCycleCensus628.lean)
sha256sum -c SHA256SUMS

