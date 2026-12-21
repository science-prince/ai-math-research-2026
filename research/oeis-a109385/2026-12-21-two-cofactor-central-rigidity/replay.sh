#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 verify.py >"$t/exact"
lean TailCertificate.lean >"$t/lean"
cmp exact.log "$t/exact"
cmp lean.log "$t/lean"
cat "$t/exact" "$t/lean"
