#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
export GIT_TERMINAL_PROMPT=0 GIT_HTTP_LOW_SPEED_LIMIT=1 GIT_HTTP_LOW_SPEED_TIME=40
unset MATHLIB_CACHE_REPO_SCOPE MATHLIB_CACHE_GET_URL MATHLIB_CACHE_PUT_URL MATHLIB_CACHE_USE_CLOUDFLARE LEAN_PATH || true
DIR="$PWD/ci/deeper-750-20261231"
V="$DIR/verdicts"
mkdir -p "$V"
W="$(mktemp -d)"
trap 'rm -rf "$W"' EXIT
mkdir "$W/compiled" "$W/archive"
F="$DIR/prepare-750.py"
PV() { python3 "$F" value "$1"; }
stage() {
  local n=$1 seconds=$2 begin end
  local -a ps
  shift 2
  begin="$(date +%s%N)"
  printf 'START %s limit=%ss\n' "$n" "$seconds"
  set +e
  timeout --foreground --signal=TERM --kill-after=3s "$seconds" "$@" </dev/null 2>&1 | tee "$V/$n.actual.log"
  ps=("${PIPESTATUS[@]}")
  set -e
  end="$(date +%s%N)"
  printf '%s ACTUAL_EXIT=%s TEE_EXIT=%s NANOSEC=%s\n' "$n" "${ps[0]}" "${ps[1]}" "$((end-begin))" | tee -a "$V/$n.actual.log" "$V/status.txt"
  if (( ps[0] != 0 )); then return "${ps[0]}"; fi
  if (( ps[1] != 0 )); then return "${ps[1]}"; fi
}
sha() { printf '%s  %s\n' "$1" "$2" | sha256sum -c; }
test "$(git cat-file -p HEAD | awk 'NR==2 && $1=="parent" {print $2}')" = "$(PV parent)"
test "$(git rev-parse HEAD)" = "${CIRCLE_SHA1:?}"
test "${CIRCLE_BRANCH:?}" = "$(PV branch)"
test "${CIRCLE_PROJECT_USERNAME:?}/${CIRCLE_PROJECT_REPONAME:?}" = "$(PV repository)"
printf 'CI_SOURCE_HEAD=%s CI_BRANCH=%s\n' "$CIRCLE_SHA1" "$CIRCLE_BRANCH" | tee "$V/source-receipt.txt"
sha256sum "$DIR/freeze.json" "$DIR/run.sh" "$F" "$PWD/.circleci/config.yml" | tee -a "$V/source-receipt.txt"

stage FrozenFileBytes 82 python3 "$F" sources "$W"
if ! command -v zstd >/dev/null; then
  stage ZstdSetup 35 bash -o pipefail -e -c 'sudo apt-get update -qq && sudo apt-get install -y zstd'
fi
stage LeanDownload 105 curl -fsSL --max-time 100 -o "$W/lean.tar.zst" \
  https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
sha "$(PV lean_release_sha256)" "$W/lean.tar.zst" | tee "$V/lean-sha.txt"
stage LeanUnpack 56 tar --zstd -xf "$W/lean.tar.zst" -C "$W"
rm "$W/lean.tar.zst"
export PATH="$W/lean-4.33.1-linux/bin:$PATH"
lean --version | tee "$V/toolchain.txt"
grep -F "$(PV lean)" "$V/toolchain.txt"
# The exact three 750 root inputs already use this precise public toolchain.

compile() {
  local n=$1 expected=$2 limit=$3 mode=$4
  local f="$W/src/$n.lean" o="$W/compiled/$n.olean"
  test -s "$f"
  if [[ "$mode" == init ]]; then
    stage "$n" "$limit" lean --root="$W/src" --threads=2 -o "$o" "$f"
  else
    stage "$n" "$limit" lake env bash -e -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"' _ \
      "$W/compiled" --root="$W/src" --threads=2 -o "$o" "$f"
  fi
  test -s "$o"
  python3 "$F" audit "$n" "$V/$n.actual.log" "$expected" | tee -a "$V/status.txt"
}

python3 "$F" stage-list > "$W/order.txt"
{
  read -r name count limit mode
  test "$name" = Cubic750IntegerMoments
  compile "$name" "$count" "$limit" "$mode"
  FC_PIN="$(PV fc)"
  FC="$W/formal-conjectures"
  git init -q "$FC"
  git -C "$FC" remote add origin https://github.com/google-deepmind/formal-conjectures.git
  stage FormalConjecturesPin 55 git -C "$FC" fetch --no-tags --depth 1 origin "$FC_PIN"
  git -C "$FC" checkout -q --detach FETCH_HEAD
  test "$(git -C "$FC" rev-parse HEAD)" = "$FC_PIN"
  test "$(cat "$FC/lean-toolchain")" = leanprover/lean4:v4.33.1
  python3 "$F" pins "$FC"
  printf 'FC_PIN=%s MATHLIB_PIN=%s PLAUSIBLE_PIN=%s\n' \
    "$FC_PIN" "$(PV mathlib)" "$(PV plausible)" | tee "$V/dep-pins.txt"
  cd "$FC"
  stage MathlibCache 265 lake exe cache get Mathlib.Tactic Mathlib.Analysis.Complex.Exponential \
    Mathlib.Analysis.SpecialFunctions.Complex.LogBounds Mathlib.Analysis.SpecialFunctions.Log.Basic \
    Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Algebra.Order.Floor.Semiring
  python3 "$F" pins "$FC" actual | tee -a "$V/dep-pins.txt"

  last=none
  while read -r name count limit mode; do
    if [[ "$name" == CubicVerifiedRoots ]]; then
      archive="$(PV archive_checkout)"
      stage ComposeArchiveDownload 48 curl -fsSL --max-time 42 -o "$W/archive.tar.gz" \
        "https://codeload.github.com/$(PV repository)/tar.gz/$archive"
      stage ComposeArchiveUnpack 35 tar --extract --gzip --file "$W/archive.tar.gz" \
        --directory "$W/archive" --strip-components=1 --wildcards \
        '*/research/mse-3202090/*/*.lean' '*/research/mse-3202090/*/replay.py'
      rm "$W/archive.tar.gz"
      stage AssembleVerifiedRoots 30 bash -e -c 'python3 "$1" "$2" "$3" > "$4"' _ \
        "$W/compose_shared.py" "$W/archive" "$W/OriginalRoot.lean" "$W/src/CubicVerifiedRoots.lean"
      sha "$(PV aggregate_sha256)" "$W/src/CubicVerifiedRoots.lean" | tee -a "$V/source-receipt.txt"
    fi
    compile "$name" "$count" "$limit" "$mode"
    last="$name"
  done
} < "$W/order.txt"
test "$last" = CubicPlain750Endpoint
printf 'THREE_SCOPED_750_ADAPTERS_ACCEPTED=1 WHOLE_ANALYTIC_750_ACCEPTED=0 FINITE_CERTIFICATE_RUN=0 OFFICIAL_STOCK_RUN=0\n' | tee -a "$V/status.txt"
