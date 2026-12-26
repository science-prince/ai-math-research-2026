#!/bin/bash
set -euo pipefail
lean="${1:-lean}"
cd -- "$(dirname -- "$0")"
sha256sum -c SHA256SUMS
"$lean" --stdin --threads=1 --trust=0 -DautoImplicit=false -DwarningAsError=true < Bias.lean
python3 replay.py Bias.lean
