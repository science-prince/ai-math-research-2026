#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
l="$(realpath "$(command -v "${LEAN_BIN:-lean}")")"
"$l" --version
"$l" BookArithmetic.lean
python3 verify_books.py
