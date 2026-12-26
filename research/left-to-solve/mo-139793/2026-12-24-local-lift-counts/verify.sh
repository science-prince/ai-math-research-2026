#!/bin/bash
set -euo pipefail
lean="${1:-lean}"
sha256sum -c SHA256SUMS
"$lean" --stdin --threads=1 --trust=0 -DautoImplicit=false -DwarningAsError=true < Local.lean
python3 replay.py
