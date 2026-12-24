#!/usr/bin/env bash
set -euo pipefail
python3 -B hull.py
node radial-m8.js 20 1000000 0 T.txt
node radial-m8.js 20 1000000 1 T.txt
