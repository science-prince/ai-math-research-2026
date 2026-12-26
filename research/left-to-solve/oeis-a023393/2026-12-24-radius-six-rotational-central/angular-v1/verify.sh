#!/usr/bin/env bash
set -euo pipefail
test "$#" -eq 1
sha256sum -c SHA256SUMS
"$1" --stdin --threads=1 --trust=0 < Angular.lean
python3 -B independent.py T.txt
node fixtures.js T.txt
