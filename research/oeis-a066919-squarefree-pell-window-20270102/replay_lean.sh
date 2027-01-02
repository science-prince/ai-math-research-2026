#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
fc="$(cd "${1:?use: replay_lean.sh /path/to/the/pinned/FormalConjectures}" && pwd)"
[[ "$(git -C "$fc" rev-parse HEAD)" == "9097e2f90e66d2f6244209cb1c07f7120d17ec53" ]]
w="$(mktemp -d)"
trap 'rm -rf -- "$w"' EXIT
mkdir -p "$w/OMAStatements" "$w/OMAReductions"
base="https://raw.githubusercontent.com/lefttosolve2/open-math-agents/1ff63243fe25f305831abda95bab341afecd483e"
copy_pinned() {
  curl --fail --silent --show-error --location "$base/$1" -o "$w/$2"
  [[ "$(git hash-object "$w/$2")" == "$3" ]]
}
copy_pinned "statements/oeis-a066919.lean" "OMAStatements/S_oeis_a066919.lean" "7647a224d1771dd71ad703c3a54fa5deea728962"
copy_pinned "reductions/oeis-a066919.R1.lean" "OMAReductions/R_oeis_a066919_R1.lean" "a61b4a7719c8021e5f9a59e543341aa7c5a83d4d"
copy_pinned "reductions/oeis-a066919.R1.H1.R1.lean" "OMAReductions/R_oeis_a066919_R1_H1_R1.lean" "63ddedfcce98a807c3eab816019f1d0422bba099"
cp "$here/SigmaSquarePell.lean" "$here/SigmaSquareFive.lean" "$w/"
cd "$fc"
lake env bash -euc '
  cd "$1"
  export LEAN_PATH="$PWD:${LEAN_PATH:-}"
  export LEAN_NUM_THREADS=1
  lean --version
  for f in OMAStatements/S_oeis_a066919.lean OMAReductions/R_oeis_a066919_R1.lean \
      OMAReductions/R_oeis_a066919_R1_H1_R1.lean SigmaSquarePell.lean; do
    lean -DmaxRecDepth=2000 -o "${f%.lean}.olean" "$f"
  done
  lean SigmaSquareFive.lean
' _ "$w"
