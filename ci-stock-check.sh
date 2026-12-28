#!/usr/bin/env bash
set -Eeuo pipefail
export GIT_TERMINAL_PROMPT=0
export PATH="$HOME/.elan/bin:$PATH"
ROOT="$PWD"
RESULT="$ROOT/ci-results"
mkdir -p "$RESULT"
BASE=304c8f35f68b0e843ae5ee0e46583923481e07e1
TARGET='proofs/oeis-a194697.R1.H1.R1.H3.lean'
PARENT='reductions/oeis-a194697.R1.H1.R1.lean'
CANDIDATE_SHA=e6d22085cd55e4f6a3907dd751486c45511ab03bac332d25c7476f6e9079e0ec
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
# Prefetch the exact required tree paths in a single normal batch after the
# initial metadata fetch. Avoid many implicit per-blob promisor requests.
git -C "$OMA" ls-tree -r FETCH_HEAD -- tools/ data/ "$PARENT" reductions/oeis-a194697.R1.lean statements/oeis-a194697.lean | awk '$2=="blob" {print $3}' | sort -u > "$work/oma-batch-blobs.txt"
count="$(wc -l < "$work/oma-batch-blobs.txt")"
echo "OMA_BATCH_BLOBS=$count"
if [ "$count" -le 0 ] || [ "$count" -gt 512 ]; then
  echo "Unexpected pinned input blob count $count (expected a nonempty batch within 512)" >&2
  exit 1
fi
git -C "$OMA" fetch --no-tags --no-write-fetch-head --recurse-submodules=no --filter=blob:none origin --stdin < "$work/oma-batch-blobs.txt"
git -C "$OMA" sparse-checkout init --no-cone
git -C "$OMA" sparse-checkout set --no-cone /tools/ /data/ "/$PARENT" /reductions/oeis-a194697.R1.lean /statements/oeis-a194697.lean
GIT_NO_LAZY_FETCH=1 git -C "$OMA" checkout -q --detach FETCH_HEAD
test "$(git -C "$OMA" rev-parse HEAD)" = "$BASE"
cd "$OMA"
printf '%s\n' "$BASE" > "$RESULT/upstream-commit.txt"
test "$(git hash-object tools/check.sh)" = d399e72ec239fd59ca92b7bc720d42580d471c12
test "$(git hash-object "$PARENT")" = 57a7933b0ff7ce710ad387cf645397b74f4ad28c
test "$(git hash-object reductions/oeis-a194697.R1.lean)" = 28a36572806e7d2760873eb09ecd3b44fbb7301c
test "$(git hash-object tools/lint.py)" = 0b4b429aaa70dccf629d6c7b668659c8b2b2b995
test "$(git hash-object statements/oeis-a194697.lean)" = e3195dee769c509d389e769f3cc1994f18297db2
test ! -e "$TARGET"
mkdir -p "$(dirname "$TARGET")"
cp "$ROOT/ci-candidate.lean" "$TARGET"
python3 -I tools/lint.py "$TARGET" data/catalog.json | tee "$RESULT/lint.json"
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
export OMA_FC="$FC" OMA_CHECK_GIT_SOURCE=1 OMA_LINT_MERGED=1 GIT_NO_LAZY_FETCH=1
set +e
bash tools/check.sh "$TARGET" "$RESULT/verdict.json"
rc=$?
set -e
printf '%s\n' "$rc" > "$RESULT/stock-exit.txt"
if [ -f "$RESULT/verdict.json" ]; then cat "$RESULT/verdict.json"; fi
test "$rc" = 0
python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); assert d.get("verdict")=="accepted",d' "$RESULT/verdict.json"
echo STOCK_ACCEPTED

