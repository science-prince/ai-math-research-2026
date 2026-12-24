#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LC_ALL=C
sha256sum -c SHA256SUMS
L="${LEAN:-lean}"
"$L" --version | grep -F 'version 4.33.1'
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
"$L" --threads=1 --trust=0 -DautoImplicit=false -DwarningAsError=true --stdin < Support.lean > "$out/lean"
diff -u EXPECTED_LEAN.txt "$out/lean"
python3 -B direct.py 9 > "$out/direct"
diff -u EXPECTED_DIRECT.txt "$out/direct"
python3 -I -B census.py 11 both | tee "$out/census"
grep -Fx 'canonical-table SHA256 61602a078d4486498a0b4158e50f527fb52c75f0600e4a4ec12999b5df42e80e' "$out/census"
printf '%s\n' 'All support, direct graph audit, and exact map counts passed.'
