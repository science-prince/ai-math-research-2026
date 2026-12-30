#!/usr/bin/env bash
set -euo pipefail
ROOT=$(pwd)
DIR="$ROOT/ci/deeper-mathlib-20261230"
V="$DIR/verdicts"
mkdir -p "$V"
(cd "$DIR"; sha256sum -c SHA256SUMS)
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT
export GIT_HTTP_LOW_SPEED_LIMIT=1 GIT_HTTP_LOW_SPEED_TIME=75
if ! command -v zstd >/dev/null; then sudo apt-get update -qq; sudo apt-get install -y zstd; fi
curl -fsSL --max-time 200 -o "$WORK/lean.tar.zst" https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
printf '%s  %s\n' 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235 "$WORK/lean.tar.zst" | sha256sum -c
tar --zstd -xf "$WORK/lean.tar.zst" -C "$WORK"
rm "$WORK/lean.tar.zst"
export PATH="$WORK/lean-4.33.1-linux/bin:$PATH"
lean --version
lean --version | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
FC_PIN=9097e2f90e66d2f6244209cb1c07f7120d17ec53
MATHLIB_PIN=0df444a360eaa60ab8c11dca51a86af692955474
FC="$WORK/formal-conjectures"
git init -q "$FC"
git -C "$FC" remote add origin https://github.com/google-deepmind/formal-conjectures.git
git -C "$FC" fetch --depth 1 origin "$FC_PIN"
git -C "$FC" checkout -q --detach FETCH_HEAD
test "$(git -C "$FC" rev-parse HEAD)" = "$FC_PIN"
test "$(python3 - "$FC/lake-manifest.json" <<'PY'
import json,sys
print(next(p["rev"] for p in json.load(open(sys.argv[1]))["packages"] if p["name"] == "mathlib"))
PY
)" = "$MATHLIB_PIN"
printf 'FC_PIN=%s\nMATHLIB_PIN=%s\nFC_TOOLCHAIN=%s\n' "$FC_PIN" "$MATHLIB_PIN" "$(cat "$FC/lean-toolchain")"
set +e
(cd "$FC"; timeout --kill-after=5s 6m lake exe cache get) 2>&1 | tee "$V/mathlib-cache.console.log"
CACHE=${PIPESTATUS[0]}
set -e
echo "MATHLIB_CACHE_EXIT=$CACHE" | tee "$V/mathlib-cache.status.log"
test "$CACHE" -eq 0
test "$(git -C "$FC/.lake/packages/mathlib" rev-parse HEAD)" = "$MATHLIB_PIN"
mkdir -p "$WORK/compiled"
rc=0
check() {
  local name=$1 result start finish
  shift
  start=$(date +%s%N)
  set +e
  "$@" 2>&1 | tee "$V/$name.actual.log"
  result=${PIPESTATUS[0]}
  set -e
  finish=$(date +%s%N)
  printf '%s ACTUAL_EXIT=%d NANOSEC=%s\n' "$name" "$result" "$((finish-start))" | tee -a "$V/$name.actual.log"
  if [ "$result" -ne 0 ] || grep -Eq 'sorryAx|uses .sorry.' "$V/$name.actual.log"; then rc=1; fi
  return 0
}
cd "$DIR"
check CubicVerifiedRoots timeout --kill-after=5s 40s lean -o "$WORK/compiled/CubicVerifiedRoots.olean" CubicVerifiedRoots.lean
cd "$FC"
for name in ConcreteRoots ConcreteTaylor ConcreteLogEndpoint; do
  check "$name" timeout --kill-after=5s 70s lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean "$2"' _ "$WORK/compiled" "$DIR/$name.lean"
done
exit "$rc"
