#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
oma=$(cd "${1:?Give the existing official Open Math Agents clone}" && pwd)
fc=$(cd "${2:?Give the pinned Formal Conjectures clone with cached Mathlib}" && pwd)
pin=3cc3e12c62895b12caf682152c8ba7ed906cdcd9
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
mkdir -p "$stage"/{OMAStatements,OMAReductions}
id=opg-subgroup-formed-by-elements-of-order-dividing-n
key=opg_subgroup_formed_by_elements_of_order_dividing_n
stage_one() {
  git -C "$oma" show "$pin:$1" > "$stage/$2"
  test "$(git hash-object "$stage/$2")" = "$3"
}
stmt=OMAStatements/S_$key.lean
r3=OMAReductions/R_${key}_R3.lean
r31=OMAReductions/R_${key}_R3_H2_R1.lean
stage_one "statements/$id.lean" "$stmt" 3b2a93bd9d87504431414fd37b9c7096ff12e9b1
stage_one "reductions/$id.R3.lean" "$r3" 8d0b353613e76c2253f8d311872d9bbc66bb6650
stage_one "reductions/$id.R3.H2.R1.lean" "$r31" 36522fad964ad17c08f1d2ecfaedcf28cdbfe782
stage_one "proofs/$id.R3.H2.R1.H1.lean" FrobeniusOriginalLower.lean bd900c8fb20363d0126ba2123d7ee55ce95ed0a5
cp "$src"/{FrobeniusElementary,FrobeniusSolvableReceipt}.lean "$stage/"
cd "$fc"
lake env bash -euo pipefail -c '
  cd "$1"
  shift
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean --version
  for f in "$@"; do
    echo "BEGIN $f"
    lean -j1 -o "${f%.lean}.olean" "$f"
    echo "ACTUAL_EXIT=0 $f"
  done
  lean -j1 FrobeniusSolvableReceipt.lean
  echo ACTUAL_EXIT=0
' bash "$stage" FrobeniusElementary.lean "$stmt" "$r3" "$r31" FrobeniusOriginalLower.lean
