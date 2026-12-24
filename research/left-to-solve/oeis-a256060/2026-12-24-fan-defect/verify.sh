#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
"${1:-lean}" --stdin --threads=1 --trust=0 < FanDefect.lean
python3 -B replay.py
