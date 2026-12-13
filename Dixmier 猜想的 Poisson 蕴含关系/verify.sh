#!/usr/bin/env bash
# Linux. Run the proof against an existing, pinned Formal Conjectures checkout.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source_file="$here/proofs/Arxiv.math.0608009.dixmier_conjecture.variants.poisson_implication.lean"
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
prepare() {
  (cd "$here" && sha256sum --check SHA256SUMS)
  {
    head -n 1 "$source_file"
    tail -n +2 "$here/verification/oma_guard.lean"
    printf '\n'
    tail -n +2 "$source_file"
    printf '\n'
    cat "$here/verification/audit.lean.txt"
  } > "$1"
  printf '%s  %s\n' 'c09d7762fdedd47c86d14b1c184f2d3a0e04b5270a50f1bcc0ef504a88863556' "$1" | sha256sum --check -
}
check_log() {
  node "$here/verification/check-log.cjs" "$1" "$2"
}
case "${1-}" in
  --prepare) prepare "$2"; exit ;;
  --check-log) check_log "$2" "$3"; exit ;;
  --compile)
    out=$2
    export LEAN_PATH="$out:$LEAN_PATH"
    for mod in FormalConjectures/Wikipedia/JacobianConjecture FormalConjectures/Arxiv/math.0608009/PoissonConjecture FormalConjectures/Arxiv/math.0608009/DixmierConjecture; do
      mkdir -p "$out/$(dirname "$mod")"
      lean -o "$out/$mod.olean" "$mod.lean"
    done
    lean --json -R "$out" "$out/Guarded.lean" | tee "$out/lean.jsonl"
    check_log "$out/lean.jsonl" Guarded.lean
    exit ;;
esac
[[ $# == 1 ]] || { echo 'Usage: bash verify.sh /path/to/formal-conjectures' >&2; exit 2; }
cd "$1"
[[ $(git rev-parse HEAD) == "$pin" ]]
[[ $(cat lean-toolchain) == 'leanprover/lean4:v4.33.1' ]]
sha256sum --check "$here/verification/FC-SHA256SUMS"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
prepare "$work/Guarded.lean"
lake build FormalConjecturesUtil
lake env bash "$here/verify.sh" --compile "$work"
