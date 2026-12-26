#!/bin/bash
set -euo pipefail
if [ -f SHA256SUMS ]; then sha256sum -c SHA256SUMS; fi
"${1:-lean}" --threads=1 --trust=0 -DautoImplicit=false -DwarningAsError=true Profiles.lean
python3 baseline.py
python3 replay.py
