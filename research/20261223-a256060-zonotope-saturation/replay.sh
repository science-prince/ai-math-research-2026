#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
LEAN=${1:-lean}
sha256sum -c SHA256SUMS
"$LEAN" --version | grep -F 'Lean (version 4.33.1,'
"$LEAN" --version | grep -Fq '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
! grep -En '\b(sorry|admit|axiom|native_decide)\b' Core.lean
lo="$("$LEAN" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean)"
diff -u LEAN.log <(printf '%s\n' "$lo")
po="$(python3 -I -B replay.py)"
diff -u REPLAY.log <(printf '%s\n' "$po")
printf '%s\n' 'Replay: Lean and independent Python both matched.'
