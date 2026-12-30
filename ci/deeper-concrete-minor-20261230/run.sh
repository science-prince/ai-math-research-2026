#!/usr/bin/env bash
set -euo pipefail
ROOT=$(pwd)
DIR="$ROOT/ci/deeper-concrete-minor-20261230"
PREV="$ROOT/ci/deeper-mathlib-20261230"
V="$DIR/verdicts"
mkdir -p "$V"
(cd "$DIR"; sha256sum -c SHA256SUMS)
(cd "$PREV"; sha256sum -c SHA256SUMS)
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT
export GIT_HTTP_LOW_SPEED_LIMIT=1 GIT_HTTP_LOW_SPEED_TIME=75
if ! command -v zstd >/dev/null; then
  sudo apt-get update -qq
  sudo apt-get install -y zstd
fi
curl -fsSL --max-time 170 -o "$WORK/lean.tar.zst" https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
printf '%s  %s\n' 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235 "$WORK/lean.tar.zst" | sha256sum -c
tar --zstd -xf "$WORK/lean.tar.zst" -C "$WORK"
rm "$WORK/lean.tar.zst"
export PATH="$WORK/lean-4.33.1-linux/bin:$PATH"
lean --version | tee "$V/toolchain.log"
grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' "$V/toolchain.log"
ARCHIVE=1e4ab3e79a0850527b90daeceb2facf61c34e003
printf 'ARCHIVE=%s\n' "$ARCHIVE" | tee "$V/dependencies.log"
mkdir -p "$WORK/research-src" "$WORK/compiled"
curl -fsSL --max-time 70 -o "$WORK/research.tar.gz" "https://codeload.github.com/science-prince/ai-math-research-2026/tar.gz/$ARCHIVE"
tar --extract --gzip --file "$WORK/research.tar.gz" --directory "$WORK/research-src" --strip-components=1 --wildcards '*/research/mse-3202090/*/*.lean' '*/research/mse-3202090/*/replay.py'
rm "$WORK/research.tar.gz"
cd "$WORK"
python3 "$DIR/compose_shared.py" "$WORK/research-src" "$PREV/CubicVerifiedRoots.lean" > CubicVerifiedRoots.lean
printf '%s  %s\n' 5fc1276c73c5686782923b279206a984f9ce796e3dde74e8943c508d68dc957d "$WORK/CubicVerifiedRoots.lean" | sha256sum -c | tee -a "$V/dependencies.log"
printf 'AGGREGATE_BYTES=%s AGGREGATE_LINES=%s\n' "$(wc -c < CubicVerifiedRoots.lean)" "$(wc -l < CubicVerifiedRoots.lean)" | tee -a "$V/dependencies.log"
test "$(wc -c < CubicVerifiedRoots.lean)" = 398542
check() {
  local name=$1 status start end
  shift
  start=$(date +%s%N)
  set +e
  "$@" 2>&1 | tee "$V/$name.actual.log"
  status=${PIPESTATUS[0]}
  set -e
  end=$(date +%s%N)
  printf '%s ACTUAL_EXIT=%d NANOSEC=%s\n' "$name" "$status" "$((end-start))" | tee -a "$V/$name.actual.log"
  if [ "$status" -ne 0 ]; then return "$status"; fi
  python3 "$DIR/check_axioms.py" "$V/$name.actual.log" | tee -a "$V/$name.actual.log"
}
check CubicVerifiedRoots timeout --kill-after=5s 180s lean --threads=2 -o "$WORK/compiled/CubicVerifiedRoots.olean" CubicVerifiedRoots.lean
FC_PIN=9097e2f90e66d2f6244209cb1c07f7120d17ec53
MATHLIB_PIN=0df444a360eaa60ab8c11dca51a86af692955474
FC="$WORK/formal-conjectures"
git init -q "$FC"
git -C "$FC" remote add origin https://github.com/google-deepmind/formal-conjectures.git
git -C "$FC" fetch --depth 1 origin "$FC_PIN"
git -C "$FC" checkout -q --detach FETCH_HEAD
test "$(git -C "$FC" rev-parse HEAD)" = "$FC_PIN"
test "$(python3 -c 'import json,sys; print(next(p["rev"] for p in json.load(open(sys.argv[1]))["packages"] if p["name"]=="mathlib"))' "$FC/lake-manifest.json")" = "$MATHLIB_PIN"
printf 'FC_PIN=%s\nMATHLIB_PIN=%s\nFC_TOOLCHAIN=%s\n' "$FC_PIN" "$MATHLIB_PIN" "$(cat "$FC/lean-toolchain")" | tee -a "$V/dependencies.log"
set +e
(cd "$FC"; timeout --kill-after=5s 5m lake exe cache get) 2>&1 | tee "$V/mathlib-cache.console.log"
CACHE=${PIPESTATUS[0]}
set -e
echo "MATHLIB_CACHE_EXIT=$CACHE" | tee -a "$V/dependencies.log"
test "$CACHE" -eq 0
test "$(git -C "$FC/.lake/packages/mathlib" rev-parse HEAD)" = "$MATHLIB_PIN"
cd "$FC"
for n in ConcreteRoots ConcreteTaylor; do
  check "$n" timeout --kill-after=5s 65s lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -o "$1/$2.olean" "$3/$2.lean"' _ "$WORK/compiled" "$n" "$PREV"
done
check ConcreteMinorSandwich timeout --kill-after=5s 85s lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean "$2"' _ "$WORK/compiled" "$DIR/ConcreteMinorSandwich.lean"
