#!/usr/bin/env bash
set -Eeuo pipefail
export GIT_TERMINAL_PROMPT=0
export PATH="$HOME/.elan/bin:$PATH"
ROOT="$PWD"
RESULT="$ROOT/ci-results"
mkdir -p "$RESULT"
BASE=bcf183d429e6560ea3e807140f072ef68a1c7538
TARGET='proofs/oeis-a109385.R1.H2.R1.H2.R1.H1.lean'
PARENT='reductions/oeis-a109385.R1.H2.R1.H2.R1.lean'
CANDIDATE_SHA=81d8d3a78eccedc96ab888b90f9de24468ee40ab686c30e1f99fb85da744f556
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
git -C "$OMA" ls-tree -r FETCH_HEAD -- tools/ data/ "$PARENT" reductions/oeis-a109385.R1.H2.R1.lean reductions/oeis-a109385.R1.lean statements/oeis-a109385.lean | awk '$2=="blob" {print $3}' | sort -u > "$work/oma-batch-blobs.txt"
count="$(wc -l < "$work/oma-batch-blobs.txt")"
echo "OMA_BATCH_BLOBS=$count"
if [ "$count" -le 0 ] || [ "$count" -gt 512 ]; then
  echo "Unexpected pinned input blob count $count (expected a nonempty batch within 512)" >&2
  exit 1
fi
git -C "$OMA" fetch --no-tags --no-write-fetch-head --recurse-submodules=no --filter=blob:none origin --stdin < "$work/oma-batch-blobs.txt"
git -C "$OMA" sparse-checkout init --no-cone
git -C "$OMA" sparse-checkout set --no-cone /tools/ /data/ "/$PARENT" /reductions/oeis-a109385.R1.H2.R1.lean /reductions/oeis-a109385.R1.lean /statements/oeis-a109385.lean
GIT_NO_LAZY_FETCH=1 git -C "$OMA" checkout -q --detach FETCH_HEAD
test "$(git -C "$OMA" rev-parse HEAD)" = "$BASE"
cd "$OMA"
printf '%s\n' "$BASE" > "$RESULT/upstream-commit.txt"
test "$(git hash-object tools/check.sh)" = d399e72ec239fd59ca92b7bc720d42580d471c12
test "$(git hash-object "$PARENT")" = 7ad2d8cd0c5a1fb59d5309ba5c317ddbebe41793
test "$(git hash-object reductions/oeis-a109385.R1.H2.R1.lean)" = f64cf7fe63dc45cfdb655a718ee5e5dbeed9139e
test "$(git hash-object tools/lint.py)" = 0b4b429aaa70dccf629d6c7b668659c8b2b2b995
test "$(git hash-object reductions/oeis-a109385.R1.lean)" = 98eb00b0acece1509949e63623d2408e11720d47
test "$(git hash-object statements/oeis-a109385.lean)" = 8bc4aea3c9ae73836ddda9f62d905abfb9135205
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

