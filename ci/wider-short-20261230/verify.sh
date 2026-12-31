#!/usr/bin/env bash
# Exact, isolated single-file stock replay. No submissions or second job.
set -euo pipefail
DIR="$(pwd)/ci/wider-short-20261230"
NAME='Arxiv.2605.12342.conjecture_1.variants.rank_3_3.lean'
F="$DIR/candidates/$NAME"
VERDICT="$DIR/verdicts/$NAME.json"
OMA_PIN=070a03bc35eb884c5921cfa27372285e347769bc
FC_PIN='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB_PIN='0df444a360eaa60ab8c11dca51a86af692955474'
BASELINE_PIN='e477d136ab36e154d813f77a0028b8d2ab97a96d'
PROOFLEN_PIN='9831b8e4970754a481762df718d2477f6720abf1'
LINT_PIN='0b4b429aaa70dccf629d6c7b668659c8b2b2b995'
CHECK_PIN='d399e72ec239fd59ca92b7bc720d42580d471c12'
NAME_SHA='c7d1ea8b4e482b474d49ff643588865f8707fe68375fcc35cbead6ab92ed5650'
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
mkdir -p "$DIR/verdicts"
echo "N187 one-file runner start at $(date -u +%FT%TZ)"
printf '%s  candidates/%s\n' "$NAME_SHA" "$NAME" | cmp "$DIR/SHA256SUMS"
(cd "$DIR" && sha256sum -c SHA256SUMS)
python3 -I -c 'import sys; assert sys.version_info >= (3, 10)'
export GIT_HTTP_LOW_SPEED_LIMIT=1 GIT_HTTP_LOW_SPEED_TIME=60
OMA="$WORK/oma"
git init -q "$OMA"
git -C "$OMA" remote add origin https://github.com/lefttosolve2/open-math-agents.git
git -C "$OMA" config remote.origin.promisor true
git -C "$OMA" config remote.origin.partialclonefilter blob:none
git -C "$OMA" config core.sparseCheckout true
git -C "$OMA" config core.sparseCheckoutCone false
printf '/tools/\n/data/catalog.json\n/proofs/%s\n' "$NAME" >"$OMA/.git/info/sparse-checkout"
git -C "$OMA" fetch -q --depth 1 --filter=blob:none origin "$OMA_PIN"
git -C "$OMA" checkout -q --detach FETCH_HEAD
test "$(git -C "$OMA" rev-parse HEAD)" = "$OMA_PIN"
test "$(git -C "$OMA" rev-parse "HEAD:proofs/$NAME")" = "$BASELINE_PIN"
test "$(git -C "$OMA" hash-object "$OMA/proofs/$NAME")" = "$BASELINE_PIN"
test "$(git -C "$OMA" hash-object "$OMA/tools/check.sh")" = "$CHECK_PIN"
test "$(git -C "$OMA" hash-object "$OMA/tools/prooflen.py")" = "$PROOFLEN_PIN"
test "$(git -C "$OMA" hash-object "$OMA/tools/lint.py")" = "$LINT_PIN"
test "$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["meta"]["upstreamCommit"])' "$OMA/data/catalog.json")" = "$FC_PIN"
printf 'OMA_PIN=%s\nBASELINE_BLOB=%s\nCHECKER_BLOB=%s\nPROOFLEN_BLOB=%s\nLINT_BLOB=%s\n' "$OMA_PIN" "$BASELINE_PIN" "$CHECK_PIN" "$PROOFLEN_PIN" "$LINT_PIN"
cp "$OMA/proofs/$NAME" "$WORK/old.lean"
python3 -I "$OMA/tools/prooflen.py" "$WORK/old.lean" "$F" | tee "$DIR/verdicts/$NAME.length.txt"
grep -Fx 'shorter 957 1784' "$DIR/verdicts/$NAME.length.txt"
python3 -I "$OMA/tools/prooflen.py" --check-headers "$WORK/old.lean" "$F"
cp "$F" "$OMA/proofs/$NAME"
python3 -I "$OMA/tools/lint.py" "$OMA/proofs/$NAME" "$OMA/data/catalog.json" | tee "$DIR/verdicts/$NAME.lint.json"
echo "Install exact Lean 4.33.1 at $(date -u +%FT%TZ)"
if ! command -v zstd >/dev/null; then sudo apt-get update -qq; sudo apt-get install -y zstd; fi
curl --fail --show-error --location --max-time 240 -o "$WORK/lean.tar.zst" https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
printf '%s  %s\n' 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235 "$WORK/lean.tar.zst" | sha256sum -c
tar --zstd -xf "$WORK/lean.tar.zst" -C "$WORK"
rm "$WORK/lean.tar.zst"
export PATH="$WORK/lean-4.33.1-linux/bin:$PATH"
lean --version | tee "$DIR/verdicts/lean-version.txt"
grep -F '819816b2' "$DIR/verdicts/lean-version.txt"
FC="$WORK/formal-conjectures"
git init -q "$FC"
git -C "$FC" remote add origin https://github.com/google-deepmind/formal-conjectures.git
git -C "$FC" fetch -q --depth 1 origin "$FC_PIN"
git -C "$FC" checkout -q --detach FETCH_HEAD
test "$(git -C "$FC" rev-parse HEAD)" = "$FC_PIN"
test "$(python3 -I -c 'import json,sys; print(next(p["rev"] for p in json.load(open(sys.argv[1]))["packages"] if p["name"]=="mathlib"))' "$FC/lake-manifest.json")" = "$MATHLIB_PIN"
git -C "$FC" diff --quiet HEAD
printf 'FC_PIN=%s\nMATHLIB_PIN=%s\nTOOLCHAIN=%s\n' "$FC_PIN" "$MATHLIB_PIN" "$(cat "$FC/lean-toolchain")"
echo "Hydrate standard pinned public cache at $(date -u +%FT%TZ)"
(cd "$FC" && lake exe cache get)
test "$(sha256sum "$OMA/proofs/$NAME" | cut -d' ' -f1)" = "$NAME_SHA"
echo "Unmodified original stock checker starts at $(date -u +%FT%TZ)"
set +e
(cd "$OMA" && OMA_FC="$FC" bash tools/check.sh "proofs/$NAME" "$VERDICT") 2>&1 | tee "$DIR/verdicts/$NAME.console.log"
status=${PIPESTATUS[0]}
set -e
printf 'BASELINE_BLOB=%s\nCHECK_SHA=%s\nSTOCK_CHECK_EXIT=%s\n' "$BASELINE_PIN" "$NAME_SHA" "$status" | tee "$DIR/verdicts/$NAME.status.txt"
if [ -s "$VERDICT" ]; then cat "$VERDICT"; else echo 'NO_VERDICT'; fi
test "$status" = 0 && test -s "$VERDICT"
python3 -I -c 'import json,sys; x=json.load(open(sys.argv[1])); assert x.get("verdict")=="accepted",x; print("ORIGINAL_STOCK_ACCEPTED "+x["reason"])' "$VERDICT"
