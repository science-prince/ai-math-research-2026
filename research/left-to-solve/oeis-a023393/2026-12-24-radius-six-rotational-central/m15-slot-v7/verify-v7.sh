#!/usr/bin/env bash
set -euo pipefail
node patterns.js
for mode in fast floyd; do
  node slot-counts.js '[[3150,3250,6],[3000,3150,3],[1850,3000,1]]' 2000000 "$mode"
  node slot-counts.js '[[3150,3250,7],[2100,3150,2]]' 2000000 "$mode"
done
