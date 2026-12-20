#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
LEAN="${LEAN:-../lts-research-recovery/toolchain/lean-4.33.1-linux/bin/lean}"
"$LEAN" ProfileCertificate.lean | diff -u LEAN-REPLAY.log -
python3 -B verify.py | diff -u PYTHON-REPLAY.log -
