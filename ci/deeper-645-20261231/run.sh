#!/usr/bin/env bash
set -euo pipefail
umask 077
export LC_ALL=C.UTF-8
export GIT_TERMINAL_PROMPT=0 GIT_HTTP_LOW_SPEED_LIMIT=1 GIT_HTTP_LOW_SPEED_TIME=36
unset MATHLIB_CACHE_REPO_SCOPE MATHLIB_CACHE_GET_URL MATHLIB_CACHE_PUT_URL MATHLIB_CACHE_USE_CLOUDFLARE LEAN_PATH || true
DIR="$PWD/ci/deeper-645-20261231"
V="$DIR/verdicts"
mkdir -p "$V"
W="$(mktemp -d)"
finish() {
  local rc=$?
  trap - EXIT
  set +e
  if [[ -d "$W/modules" ]]; then
    mkdir -p "$V/modules"
    find "$W/modules" -maxdepth 1 -type f \( -name '*.actual.log' -o -name status.json -o -name lean-version.txt \) \
      -exec cp -- {} "$V/modules/" \;
  fi
  rm -rf -- "$W"
  exit "$rc"
}
trap finish EXIT
trap 'exit 124' TERM
mkdir "$W/archive"
F="$DIR/prepare-645.py"
PV() { python3 "$F" value "$1"; }
stage() {
  local n=$1 seconds=$2 start end
  local -a ps
  shift 2
  start="$(date +%s%N)"
  printf 'START %s limit=%ss\n' "$n" "$seconds"
  set +e
  timeout --foreground --signal=TERM --kill-after=2s "$seconds" "$@" </dev/null 2>&1 | tee "$V/$n.actual.log"
  ps=("${PIPESTATUS[@]}")
  set -e
  end="$(date +%s%N)"
  printf '%s ACTUAL_EXIT=%s TEE_EXIT=%s NANOSEC=%s\n' "$n" "${ps[0]}" "${ps[1]}" "$((end-start))" \
    | tee -a "$V/$n.actual.log" "$V/status.txt"
  if (( ps[0] != 0 )); then return "${ps[0]}"; fi
  if (( ps[1] != 0 )); then return "${ps[1]}"; fi
}
sha() { printf '%s  %s\n' "$1" "$2" | sha256sum -c; }

head="$(git rev-parse HEAD)"
parent="$(git cat-file -p HEAD | awk '/^parent /{n++; h=$2} END{if(n==1)print h}')"
printf 'CI_HEAD=%s CI_PARENT=%s CI_BRANCH=%s\n' "$head" "$parent" "${CIRCLE_BRANCH:-<missing>}" \
  | tee "$V/source-receipt.txt"
test "$parent" = "$(PV parent)"
test "$head" = "${CIRCLE_SHA1:?}"
test "${CIRCLE_BRANCH:?}" = "$(PV branch)"
test "${CIRCLE_PROJECT_USERNAME:?}/${CIRCLE_PROJECT_REPONAME:?}" = "$(PV repository)"
test "${CIRCLE_JOB:?}" = "$(PV job)"
sha256sum "$DIR/freeze.json" "$DIR/run.sh" "$F" "$PWD/.circleci/config.yml" | tee -a "$V/source-receipt.txt"
printf 'PUBLIC_PROJECT_ONLY=1 FINITE_SWEEP=0 OFFICIAL_STOCK_RUN=0 PERSISTENT_CACHE=0\n' \
  | tee -a "$V/source-receipt.txt"
command -v zstd >/dev/null

stage FrozenFileBytes 70 python3 "$F" sources "$W"
stage LeanDownload 85 curl -fsSL --max-time 80 -o "$W/lean.tar.zst" \
  https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
sha "$(PV lean_release_sha256)" "$W/lean.tar.zst" | tee "$V/lean-sha.txt"
stage LeanUnpack 42 tar --zstd -xf "$W/lean.tar.zst" -C "$W"
rm -- "$W/lean.tar.zst"
export PATH="$W/lean-4.33.1-linux/bin:$PATH"
lean --version | tee "$V/toolchain.txt"
grep -F "$(PV lean)" "$V/toolchain.txt"

FC="$W/formal-conjectures"
FC_PIN="$(PV fc)"
git init -q "$FC"
git -C "$FC" remote add origin https://github.com/google-deepmind/formal-conjectures.git
stage FormalConjecturesPin 40 git -C "$FC" fetch --no-tags --depth 1 origin "$FC_PIN"
git -C "$FC" checkout -q --detach FETCH_HEAD
test "$(git -C "$FC" rev-parse HEAD)" = "$FC_PIN"
test "$(cat "$FC/lean-toolchain")" = leanprover/lean4:v4.33.1
python3 "$F" pins "$FC"
printf 'FC_PIN=%s MATHLIB_PIN=%s PLAUSIBLE_PIN=%s\n' \
  "$FC_PIN" "$(PV mathlib)" "$(PV plausible)" | tee "$V/dep-pins.txt"
(
  cd "$FC"
  stage MathlibCache 190 lake exe cache get Mathlib.Tactic Mathlib.Analysis.Complex.Exponential \
    Mathlib.Analysis.SpecialFunctions.Complex.LogBounds Mathlib.Analysis.SpecialFunctions.Log.Basic \
    Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Algebra.Order.Floor.Semiring
)
python3 "$F" pins "$FC" actual | tee -a "$V/dep-pins.txt"

archive="$(PV archive_checkout)"
stage ComposeArchiveDownload 36 curl -fsSL --max-time 32 -o "$W/archive.tar.gz" \
  "https://codeload.github.com/$(PV repository)/tar.gz/$archive"
stage ComposeArchiveUnpack 21 tar --extract --gzip --file "$W/archive.tar.gz" \
  --directory "$W/archive" --strip-components=1 --wildcards \
  '*/research/mse-3202090/*/*.lean' '*/research/mse-3202090/*/replay.py'
rm -- "$W/archive.tar.gz"
stage AssembleVerifiedRoots 22 bash -e -c 'python3 "$1" "$2" "$3" > "$4"' _ \
  "$W/compose_shared.py" "$W/archive" "$W/OriginalRoot.lean" "$W/src/CubicVerifiedRoots.lean"
sha "$(PV aggregate_sha256)" "$W/src/CubicVerifiedRoots.lean" | tee -a "$V/source-receipt.txt"

# The stage manifest verifies ALL hydrated bytes before any Lean module,
# then first checks the Real scalar/Tangent interfaces. The shared symbolic
# core is compiled later, once. Each stage stops on its first real error.
(
  cd "$FC"
  # Lean subprocesses use cwd=$W/src. Resolve Lake's search entries
  # from its original FC checkout first, even if Lake emitted relative paths.
  stage Modular645 398 lake env python3 -c 'import os,sys
parts=os.environ.get("LEAN_PATH","").split(os.pathsep)
os.environ["LEAN_PATH"]=os.pathsep.join(os.path.abspath(x) for x in parts if x)
os.execv(sys.executable,[sys.executable]+sys.argv[1:])' "$W/replay_modules.py" \
    "$W/stage-manifest.json" "$W/src" "$W/modules" --compile-budget "$(PV compile_budget_s)"
)
test -s "$W/modules/status.json"
python3 - "$W/modules/status.json" <<'PY'
import json,sys
rows=json.load(open(sys.argv[1],encoding="utf-8"))
assert len(rows)==31 and rows[-1]["module"]=="Cubic645FullAnalytic"
assert all(r["exit"]==0 and not r["extra_axioms"] for r in rows)
assert rows[-1]["final_target_reported"] is True
PY
printf 'ANALYTIC_645_ACCEPTED=1 FINITE_CERTIFICATE_RUN=0 OFFICIAL_STOCK_RUN=0\n' \
  | tee -a "$V/status.txt"
