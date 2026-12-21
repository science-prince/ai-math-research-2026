#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean_bin="$(realpath "$(command -v "${LEAN_BIN:-lean}")")"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp"
"$lean_bin" --version
gzip -cd cutoffs.csv.gz > "$tmp/cutoffs.csv"
python3 verify.py --check-csv "$tmp/cutoffs.csv"
python3 verify.py --csv | cmp - "$tmp/cutoffs.csv"
"$lean_bin" -o "$tmp/RatioCore.olean" RatioCore.lean
"$lean_bin" -o "$tmp/Binomial.olean" Binomial.lean
{ cat CutoffCore.lean; python3 verify.py --lean "$@"; } | "$lean_bin" --stdin
