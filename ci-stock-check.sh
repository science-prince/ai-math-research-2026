#!/usr/bin/env bash
set -Eeuo pipefail
export GIT_TERMINAL_PROMPT=0
export PATH="$HOME/.elan/bin:$PATH"
ROOT="$PWD"
RESULT="$ROOT/ci-results"
mkdir -p "$RESULT"
BASE=2e867b9b0f64fc5e7d367519e317d59f789095a0
TARGET='reductions/oeis-a259544.R1.H1.R1.H1.R1.H1.R1.H1.R2.lean'
PARENT='reductions/oeis-a259544.R1.H1.R1.H1.R1.H1.R1.lean'
CANDIDATE_SHA=12c5c5236cd3699c64d17c40955795950f6d7f1ddc6760024958572a7aced19d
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
git -C "$OMA" sparse-checkout set --no-cone /tools/ /data/ "/$PARENT" /reductions/oeis-a259544.R1.H1.R1.H1.R1.lean /reductions/oeis-a259544.R1.H1.R1.lean /reductions/oeis-a259544.R1.lean /statements/oeis-a259544.lean
git -C "$OMA" checkout -q --detach FETCH_HEAD
test "$(git -C "$OMA" rev-parse HEAD)" = "$BASE"
cd "$OMA"
printf '%s\n' "$BASE" > "$RESULT/upstream-commit.txt"
test "$(git hash-object tools/check.sh)" = d399e72ec239fd59ca92b7bc720d42580d471c12
test "$(git hash-object "$PARENT")" = 02dde2758a7a7df75cddaa34208da177dc8ba15e
test "$(git hash-object reductions/oeis-a259544.R1.H1.R1.H1.R1.lean)" = 33386c91b6b3f7392baa947e0cd2955b7e325cf3
test "$(git hash-object reductions/oeis-a259544.R1.H1.R1.lean)" = f52f71362e6474581744a921bcc873cda8b1f3c3
test "$(git hash-object reductions/oeis-a259544.R1.lean)" = 3e8da169e68b85a8023baee2a86322fcfceced48
test "$(git hash-object statements/oeis-a259544.lean)" = 07b55007231e95c52ba5c32fb6a5f2f0291b9b36
test ! -e "$TARGET"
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
export OMA_FC="$FC" OMA_CHECK_GIT_SOURCE=1 OMA_LINT_MERGED=1
set +e
bash tools/check.sh "$TARGET" "$RESULT/verdict.json"
rc=$?
set -e
printf '%s\n' "$rc" > "$RESULT/stock-exit.txt"
if [ -f "$RESULT/verdict.json" ]; then cat "$RESULT/verdict.json"; fi
test "$rc" = 0
python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); assert d.get("verdict")=="accepted",d' "$RESULT/verdict.json"
echo STOCK_ACCEPTED
