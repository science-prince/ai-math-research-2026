#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
LEAN="$(realpath "$(command -v "${LEAN_BIN:-lean}")")"
"$LEAN" --version
"$LEAN" SmallBooks.lean
python3 -B verify_small_books.py
