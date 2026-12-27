#!/usr/bin/env bash
set -Eeuo pipefail
export GIT_TERMINAL_PROMPT=0
export PATH="$HOME/.elan/bin:$PATH"
ROOT="$PWD"
RESULT="$ROOT/ci-results"
mkdir -p "$RESULT"
BASE=2e867b9b0f64fc5e7d367519e317d59f789095a0
PROOF='proofs/mse-1595838.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean'
CANDIDATE_SHA=6d4d6bbdbc2c28d37e99ff7f95aec2bcdffe0d0e70a9e2da8067a4b4b94ddfaa
trap 'rc=$?; printf "RUN_EXIT=%s\n" "$rc" | tee "$RESULT/job-exit.txt"; exit "$rc"' EXIT
echo BEGIN; nproc; free -h; df -h .
cat "$ROOT/ci-candidate-v6b-01.b64" "$ROOT/ci-candidate-v6b-02.b64" "$ROOT/ci-candidate-v6b-03.b64" | base64 -d | gzip -d > "$ROOT/ci-candidate.lean"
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
git -C "$OMA" sparse-checkout set --no-cone /tools/ /data/ '/reductions/mse-1595838.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean' '/reductions/mse-1595838.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean' '/reductions/mse-1595838.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean' '/reductions/mse-1595838.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.lean' '/reductions/mse-1595838.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.lean' '/reductions/mse-1595838.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.lean' '/reductions/mse-1595838.R1.H2.R1.H2.R1.H2.R2.H1.R1.lean' '/reductions/mse-1595838.R1.H2.R1.H2.R1.H2.R2.lean' '/reductions/mse-1595838.R1.H2.R1.H2.R1.lean' '/reductions/mse-1595838.R1.H2.R1.lean' '/reductions/mse-1595838.R1.lean' '/statements/mse-1595838.lean'
git -C "$OMA" checkout -q --detach FETCH_HEAD
test "$(git -C "$OMA" rev-parse HEAD)" = "$BASE"
cd "$OMA"
test "$(git hash-object 'reductions/mse-1595838.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean')" = c79dac2bf15672c2df3cf7c2f9919a76b2bad3bc
test "$(git hash-object 'reductions/mse-1595838.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean')" = 469d145845a424569ade0f424ccdaf255b2a3c29
test "$(git hash-object 'reductions/mse-1595838.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean')" = 09a05cc8c38d04ef761aa3120ba56f5009bd55e3
test "$(git hash-object 'reductions/mse-1595838.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.lean')" = fe672715a7c32a4d0d6d1b60352f6ab5dc0ed77b
test "$(git hash-object 'reductions/mse-1595838.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.lean')" = 45a7b82f1e5790fb59fdcf08bafa0cc2f93fa693
test "$(git hash-object 'reductions/mse-1595838.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.lean')" = 3e19cc864d94307f17517a74af65fd1189a3b24a
test "$(git hash-object 'reductions/mse-1595838.R1.H2.R1.H2.R1.H2.R2.H1.R1.lean')" = e42281c7deb818bc163f55685e32cc8f47c4a9a1
test "$(git hash-object 'reductions/mse-1595838.R1.H2.R1.H2.R1.H2.R2.lean')" = 91703d3bfa5bbebd0d30f4fb53b79a120ad73753
test "$(git hash-object 'reductions/mse-1595838.R1.H2.R1.H2.R1.lean')" = d2f4808f8e76b06ddeef52d45a9dad597037473a
test "$(git hash-object 'reductions/mse-1595838.R1.H2.R1.lean')" = 90d3dbed63e99a3ad3fdce847acbb066b919a4f6
test "$(git hash-object 'reductions/mse-1595838.R1.lean')" = 8dc2f3415af054307d909b4e1b0b2b9e2ae633c8
test "$(git hash-object 'statements/mse-1595838.lean')" = ae020b3126d8ccbffaaf6bcecad5fd3d08cb0d1a
printf '%s\n' "$BASE" > "$RESULT/upstream-commit.txt"
test "$(git hash-object tools/check.sh)" = d399e72ec239fd59ca92b7bc720d42580d471c12
test -z "$(git ls-tree --name-only HEAD -- "$PROOF")"
test "$(git rev-parse 'HEAD:reductions/mse-1595838.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean')" = c79dac2bf15672c2df3cf7c2f9919a76b2bad3bc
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
