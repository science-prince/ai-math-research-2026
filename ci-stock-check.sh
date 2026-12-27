#!/usr/bin/env bash
set -Eeuo pipefail
export GIT_TERMINAL_PROMPT=0
export PATH="$HOME/.elan/bin:$PATH"
ROOT="$PWD"
RESULT="$ROOT/ci-results"
mkdir -p "$RESULT"
BASE=2e867b9b0f64fc5e7d367519e317d59f789095a0
PROOF='proofs/Erdos931.erdos_931.variants.additional_condition.R3.H2.R1.H2.lean'
CANDIDATE_SHA=e7eba77626c7012a7ab3b26f417851a87be4731f663704ea0c9d3da5dc2a67b6
trap 'rc=$?; printf "RUN_EXIT=%s\n" "$rc" | tee "$RESULT/job-exit.txt"; exit "$rc"' EXIT
echo BEGIN; nproc; free -h; df -h .
sha256sum "$ROOT/ci-candidate.lean"
test "$(sha256sum "$ROOT/ci-candidate.lean" | cut -d' ' -f1)" = "$CANDIDATE_SHA"
work="$(mktemp -d)"
OMA="$work/oma"
FC="$work/fc"
mkdir -p "$OMA" "$FC"
git -C "$OMA" init -q
git -C "$OMA" remote add origin https://github.com/lefttosolve2/open-math-agents.git
git -C "$OMA" config remote.origin.promisor true
git -C "$OMA" config remote.origin.partialclonefilter blob:none
git -C "$OMA" fetch --depth 1 --filter=blob:none origin "$BASE"
git -C "$OMA" sparse-checkout init --no-cone
git -C "$OMA" sparse-checkout set --no-cone /tools/ /data/ '/reductions/Erdos931.erdos_931.variants.additional_condition.R3.lean' '/reductions/Erdos931.erdos_931.variants.additional_condition.R3.H2.R1.lean'
git -C "$OMA" checkout -q --detach FETCH_HEAD
test "$(git -C "$OMA" rev-parse HEAD)" = "$BASE"
cd "$OMA"
test "$(git hash-object 'reductions/Erdos931.erdos_931.variants.additional_condition.R3.H2.R1.lean')" = f7561f3d65ab4980869dbb61471bcfc46f3f66ea
printf '%s\n' "$BASE" > "$RESULT/upstream-commit.txt"
test "$(git hash-object tools/check.sh)" = d399e72ec239fd59ca92b7bc720d42580d471c12
test -z "$(git ls-tree --name-only HEAD -- "$PROOF")"
test "$(git rev-parse 'HEAD:reductions/Erdos931.erdos_931.variants.additional_condition.R3.H2.R1.lean')" = f7561f3d65ab4980869dbb61471bcfc46f3f66ea
mkdir -p "$(dirname "$PROOF")"
cp "$ROOT/ci-candidate.lean" "$PROOF"
export OMA_LINT_BASE="$BASE"
python3 -I tools/lint.py "$PROOF" data/catalog.json | tee "$RESULT/lint.json"
FC_COMMIT="$(python3 -I -c 'import json; print(json.load(open("data/catalog.json"))["meta"]["upstreamCommit"])')"
printf '%s\n' "$FC_COMMIT" > "$RESULT/formal-conjectures-commit.txt"
git -C "$FC" init -q
git -C "$FC" remote add origin https://github.com/google-deepmind/formal-conjectures.git
git -C "$FC" fetch -q --depth 1 origin "$FC_COMMIT"
git -C "$FC" checkout -q FETCH_HEAD
test "$(git -C "$FC" rev-parse HEAD)" = "$FC_COMMIT"
if [ ! -x "$HOME/.elan/bin/lake" ]; then
  curl -fLsS --max-time 60 https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o "$work/elan-init.sh"
  sh "$work/elan-init.sh" -y --default-toolchain none
fi
cd "$FC"
lake env lean --version | tee "$RESULT/lean-version.txt"
lake exe cache get
cd "$OMA"
export OMA_FC="$FC" OMA_CHECK_GIT_SOURCE=1 OMA_LINT_MERGED=1
set +e
bash tools/check.sh "$PROOF" "$RESULT/verdict.json"
rc=$?
set -e
printf '%s\n' "$rc" > "$RESULT/stock-exit.txt"
if [ -f "$RESULT/verdict.json" ]; then cat "$RESULT/verdict.json"; fi
test "$rc" = 0
python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); assert d.get("verdict")=="accepted",d' "$RESULT/verdict.json"
echo STOCK_ACCEPTED
