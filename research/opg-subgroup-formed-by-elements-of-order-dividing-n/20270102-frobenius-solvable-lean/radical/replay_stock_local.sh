#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
oma=$(cd "${1:?Supply existing official Open Math Agents checkout}" && pwd)
export OMA_FC=$(cd "${2:?Supply pinned Formal Conjectures checkout}" && pwd)
export OMA_LINT_MERGED=1 LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1
pin=b97c09391903b84fa04a8947d240d919c7345273
id=opg-subgroup-formed-by-elements-of-order-dividing-n
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
mkdir -p "$stage"/{tools,data,statements,reductions,proofs}
stage_one() {
  git -C "$oma" show "$pin:$1" > "$stage/$1"
  test "$(git hash-object "$stage/$1")" = "$2"
}
stage_one tools/check.sh d399e72ec239fd59ca92b7bc720d42580d471c12
stage_one tools/lint.py 0b4b429aaa70dccf629d6c7b668659c8b2b2b995
stage_one tools/oma_stage.lean e0e6064c6c70e6e184a9186571a4a4131bfc128b
stage_one tools/oma_guard.lean b706f59bb5a3532a0bbff16dc0ca4003d4095aa2
stage_one tools/oma_audit.lean 9015b86e89b0de2725b18088f46a3bdc330b3a7b
stage_one data/catalog.json ca30a256211b55b95aa9cf93367ee09cb4f90c36
stage_one data/extra.json d085cd123b6e5cd14cfff0bd848d0c394728a48b
stage_one data/twins.json ab1a432733b10afe22170d54e94ab285bc512681
stage_one "statements/$id.lean" 3b2a93bd9d87504431414fd37b9c7096ff12e9b1
stage_one "reductions/$id.R3.lean" 8d0b353613e76c2253f8d311872d9bbc66bb6650
cp "$src/$id.R3.H2.R2.lean" "$stage/reductions/"
cp "$src/$id.R3.H2.R2.H1.lean" "$stage/proofs/"
test "$(git hash-object "$stage/reductions/$id.R3.H2.R2.lean")" = 67c8e8622240d26fa2961331817c0a98a1f7aa74
test "$(git hash-object "$stage/proofs/$id.R3.H2.R2.H1.lean")" = 09e6d68eb3ce9ef866de95a8ceb2878e72b7745a
cd "$stage"
bash tools/check.sh "reductions/$id.R3.H2.R2.lean" reduction-verdict.json
cat reduction-verdict.json
bash tools/check.sh "proofs/$id.R3.H2.R2.H1.lean" h1-verdict.json
cat h1-verdict.json
