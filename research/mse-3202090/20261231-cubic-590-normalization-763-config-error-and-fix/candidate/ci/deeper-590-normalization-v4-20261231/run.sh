#!/usr/bin/env bash
set -euo pipefail
umask 077
export LC_ALL=C.UTF-8 GIT_TERMINAL_PROMPT=0 GIT_HTTP_LOW_SPEED_LIMIT=1 GIT_HTTP_LOW_SPEED_TIME=22
unset MATHLIB_CACHE_REPO_SCOPE MATHLIB_CACHE_GET_URL MATHLIB_CACHE_PUT_URL MATHLIB_CACHE_USE_CLOUDFLARE LEAN_PATH PYTHONOPTIMIZE PYTHONHOME PYTHONPATH || true
DIR="$PWD/ci/deeper-590-normalization-v4-20261231"
V="$DIR/verdicts"
mkdir -p "$V"
W="$(mktemp -d)"
finish() {
  local rc=$?
  trap - EXIT
  set +e
  rm -rf -- "$W"
  exit "$rc"
}
trap finish EXIT
trap 'exit 124' TERM INT
F="$DIR/prepare.py"
PV() { python3 "$F" value "$1"; }
stage() {
  local n=$1 secs=$2 start end
  local -a ps
  shift 2
  start="$(date +%s%N)"
  printf 'START_STAGE=%s TIME_CAP=%ss\n' "$n" "$secs"
  set +e
  timeout --foreground --signal=TERM --kill-after=2s "$secs" "$@" </dev/null 2>&1 | tee "$V/$n.actual.log"
  ps=("${PIPESTATUS[@]}")
  set -e
  end="$(date +%s%N)"
  printf '%s ACTUAL_EXIT=%s TEE_EXIT=%s NANOSEC=%s\n' "$n" "${ps[0]}" "${ps[1]}" "$((end-start))" \
    | tee -a "$V/$n.actual.log" "$V/stage-status.txt"
  if (( ps[0] != 0 )); then return "${ps[0]}"; fi
  if (( ps[1] != 0 )); then return "${ps[1]}"; fi
}
sha() { printf '%s  %s\n' "$1" "$2" | sha256sum -c; }

head="${CIRCLE_SHA1:?}"
parent="$(cat "$DIR/.verified-parent")"
printf 'CI_HEAD=%s CI_PARENT=%s CI_BRANCH=%s\n' "$head" "$parent" "${CIRCLE_BRANCH:-<missing>}" \
 | tee "$V/source-receipt.txt"
test "$parent" = "$(PV parent)"
test "$head" = "${CIRCLE_SHA1:?}"
test "${CIRCLE_BRANCH:?}" = "$(PV branch)"
test "${CIRCLE_PROJECT_USERNAME:?}/${CIRCLE_PROJECT_REPONAME:?}" = "$(PV repo)"
test "${CIRCLE_JOB:?}" = "$(PV job)"
test -z "${CIRCLE_TAG:-}"
test "$(uname -m)" = x86_64
sha256sum "$PWD/.circleci/config.yml" "$DIR/freeze.json" "$F" "$DIR/run.sh" | tee -a "$V/source-receipt.txt"
printf 'PUBLIC_PROJECT_ONLY=1 NORMALIZATION_V4_ONLY=1 AGGREGATE_SOURCE_DOWNLOAD=0 LATER_C_SOURCE_DOWNLOAD=0 ACTUAL_STOCK_PROBLEM_CHECKER=0 FINITE_SWEEP=0 OFFICIAL_ACTION=0 PERSISTENT_CACHE=0\n' \
 | tee -a "$V/source-receipt.txt"
command -v zstd >/dev/null
mkdir "$V/modules" "$W/home"
export HOME="$W/home" XDG_CACHE_HOME="$W/home/.cache"
stage FrozenFileBytes 42 python3 "$F" sources "$W"
grep -Fx "FROZEN_SOURCE_COUNT=16 AUDIT_COMMAND_COUNT=132" "$V/FrozenFileBytes.actual.log"
stage LeanDownload 32 curl -fsSL --retry 0 --max-time 30 -o "$W/lean.tar.zst" \
 https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
sha "$(PV lean_release_sha256)" "$W/lean.tar.zst" | tee "$V/lean-sha.txt"
stage LeanUnpack 24 tar --zstd -xf "$W/lean.tar.zst" -C "$W"
rm -- "$W/lean.tar.zst"
export PATH="$W/lean-4.33.1-linux/bin:$PATH"
lean --version | tee "$V/toolchain.txt"
grep -F "$(PV lean)" "$V/toolchain.txt"
stage PureNormalizationFoundation 56 python3 "$F" replay "$W" "$V/modules" pure
test -s "$V/modules/stage-PureNormalizationDependencies.json"
grep -F 'NORMALIZATION_V4_INIT_DEPS=1' "$V/PureNormalizationFoundation.actual.log"
# No Mathlib setup begins before the ten pure prerequisites. Only the minimal adapter closure is fetched and compiled.
FC="$W/formal-conjectures"
FC_PIN="$(PV fc)"
git init -q "$FC"
git -C "$FC" remote add origin https://github.com/google-deepmind/formal-conjectures.git
stage FormalConjecturesPin 16 git -C "$FC" fetch --no-tags --depth 1 origin "$FC_PIN"
git -C "$FC" checkout -q --detach FETCH_HEAD
test "$(git -C "$FC" rev-parse HEAD)" = "$FC_PIN"
test "$(cat "$FC/lean-toolchain")" = leanprover/lean4:v4.33.1
python3 "$F" pins "$FC"
printf 'FC_PIN=%s MATHLIB_PIN=%s PLAUSIBLE_PIN=%s\n' "$FC_PIN" "$(PV mathlib)" "$(PV plausible)" \
 | tee "$V/dep-pins.txt"
cache_args="$(python3 "$F" cache-args)"
mapfile -t cache_targets <<< "$cache_args"
(
  cd "$FC"
  stage MathlibCache 120 lake exe cache get "${cache_targets[@]}"
  python3 "$F" pins "$FC" actual | tee -a "$V/dep-pins.txt"
  stage MathlibNormalization 72 lake env python3 "$F" replay "$W" "$V/modules" mathlib
)
test -s "$V/modules/stage-Normalization.json"
grep -F 'ACTUAL_NORMALIZATION_V4=1 TARGET=Cubic590NormalizedBudget.ordered_column_penalty MODULES=16 STANDARD_AUDITS=132' \
 "$V/MathlibNormalization.actual.log" | tee -a "$V/stage-status.txt"
