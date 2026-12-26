#!/usr/bin/env bash
set -euo pipefail
sha256sum -c SHA256SUMS.v2
python3 -B fine-margins.py
export GRAPH_BUDGET=100000
node near-slices.js 13 900000 1 24000000 2 1 70 71 27 64 T.txt ac
node near-slices.js 13 900000 1 30000000 2 1 70 71 27 64 T.txt plain
node near-slices.js 13 900000 1 24000000 2 1 70 71 0 17 T.txt ac
