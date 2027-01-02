#!/usr/bin/env bash
# Run only in an authorized Free/public CPU project; no credentials in this script.
set -euo pipefail
unset OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_CHECK_GIT_SOURCE OMA_NO_LOCAL_CHECKS
[[ "${CIRCLE_BRANCH:-}" == dot/20270102-public-h2-verifier ]]
[[ "${CIRCLE_PROJECT_USERNAME:-}" == science-prince && "${CIRCLE_PROJECT_REPONAME:-}" == ai-math-research-2026 ]]
export GIT_TERMINAL_PROMPT=0
a=99d2761e64a5223a33c3d278bc325af6d3bfa4af
main=55c23904b848c9ed0024dc01b968a81011e69e66
fc_commit=9097e2f90e66d2f6244209cb1c07f7120d17ec53
proof=proofs/mse-3202090.R1.H2.R3.H1.R1.H2.lean
out="$PWD/receipts"; mkdir -p "$out"
work="$PWD/exact-stock-work"; mkdir -p "$work/home"
export HOME="$work/home"
{
  printf 'source_branch=%s\nsource_commit=%s\n' "$CIRCLE_BRANCH" "$CIRCLE_SHA1"
  uname -m
  grep -E 'MemTotal|MemAvailable' /proc/meminfo
  nproc
  for x in /sys/fs/cgroup/memory.max /sys/fs/cgroup/memory/memory.limit_in_bytes; do [[ ! -r "$x" ]] || cat "$x"; done
  printf 'official=%s\nformal_conjectures=%s\narchive=%s\n' "$main" "$fc_commit" "$a"
} > "$out/platform.txt"
cat "$out/platform.txt"
# Fail safely if this is not a sufficiently large worker. No larger/paid executor fallback.
[[ $(uname -m) == x86_64 ]]
mem_kib=$(awk '/^MemTotal:/ {print $2}' /proc/meminfo)
[[ "$mem_kib" -ge 11500000 ]]
for x in /sys/fs/cgroup/memory.max /sys/fs/cgroup/memory/memory.limit_in_bytes; do
  if [[ -r "$x" ]]; then
    cap=$(cat "$x"); if [[ "$cap" =~ ^[0-9]{1,17}$ ]]; then (( cap >= 11776000000 )); fi
  fi
done
archive=https://raw.githubusercontent.com/science-prince/ai-math-research-2026/$a/research/mse-3202090/20270102-v11-original-stock-rejected/exact-v11-hybrid.lean.xz
curl --fail --silent --show-error --location --max-time 80 -o "$work/exact.lean.xz" "$archive"
printf '6817ac2bac5196e0e103999fc7fd73e0e20ff05e1b83fe47da69df34d3eb0afb  %s\n' "$work/exact.lean.xz" | sha256sum -c -
git init -q "$work/oma"
git -C "$work/oma" remote add origin https://github.com/lefttosolve2/open-math-agents.git
git -C "$work/oma" config remote.origin.promisor true
git -C "$work/oma" config remote.origin.partialclonefilter blob:none
git -C "$work/oma" sparse-checkout set --no-cone '/tools/' '/data/catalog.json' '/data/extra.json' '/data/extra2.json' '/data/extra3.json.gz' '/data/twins.json' '/data/placeholders.json' '/data/cs_lean.json' '/reductions/mse-3202090.R1.lean' '/reductions/mse-3202090.R1.H2.R3.lean' '/reductions/mse-3202090.R1.H2.R3.H1.R1.lean' '/statements/mse-3202090.lean'
git -C "$work/oma" fetch --no-tags --depth 1 --filter=blob:none origin "$main"
git -C "$work/oma" checkout --detach -q FETCH_HEAD
[[ $(git -C "$work/oma" rev-parse HEAD) == "$main" ]]
mkdir -p "$work/oma/proofs"
xz -dc "$work/exact.lean.xz" > "$work/oma/$proof"
printf '02ae604f58e9dd94b07f71964e44374a97a707523b24327dba8d6d56dd78e919  %s\n' "$work/oma/$proof" | sha256sum -c -
[[ $(git hash-object "$work/oma/$proof") == 33fc5315fa1118164a87ec1ccd3249dec7bcbf1d ]]
cd "$work/oma"
while read -r sha path; do test "$(git hash-object "$path")" = "$sha"; done <<'PINS'
d399e72ec239fd59ca92b7bc720d42580d471c12 tools/check.sh
0b4b429aaa70dccf629d6c7b668659c8b2b2b995 tools/lint.py
e0e6064c6c70e6e184a9186571a4a4131bfc128b tools/oma_stage.lean
b706f59bb5a3532a0bbff16dc0ca4003d4095aa2 tools/oma_guard.lean
ca30a256211b55b95aa9cf93367ee09cb4f90c36 data/catalog.json
f34f8498bc1befe8d7e915c328fdbd1ad519579b reductions/mse-3202090.R1.H2.R3.H1.R1.lean
f95665cffb41a1df7339fb7e8b39c790b3473124 reductions/mse-3202090.R1.H2.R3.lean
c5f46180f6e99562c6bc5b8a9bb2f40e3b4b2251 reductions/mse-3202090.R1.lean
4512f1e969ffdbf4bca83c370dc80b0d61e24231 statements/mse-3202090.lean
PINS
[[ $(python3 -c 'import json; print(json.load(open("data/catalog.json"))["meta"]["upstreamCommit"])') == "$fc_commit" ]]
export OMA_FC="$work/fc" LEAN_NUM_THREADS=1 GIT_TERMINAL_PROMPT=0
# Prefer standard public pinned binaries and libraries; everything installs only into this worker.
curl --fail --silent --show-error --location --max-time 120 -o "$work/lean.tar.zst" https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
mkdir -p "$work/lean"
tar --zstd -xf "$work/lean.tar.zst" --strip-components=1 -C "$work/lean"
export PATH="$work/lean/bin:$PATH"
lean --version | tee "$out/lean-version.txt"
grep -q 'version 4.33.1,' "$out/lean-version.txt"
git init -q "$OMA_FC"
git -C "$OMA_FC" remote add origin https://github.com/google-deepmind/formal-conjectures.git
git -C "$OMA_FC" fetch --depth 1 --no-tags origin "$fc_commit"
git -C "$OMA_FC" checkout --detach -q FETCH_HEAD
[[ $(git -C "$OMA_FC" rev-parse HEAD) == "$fc_commit" && $(cat "$OMA_FC/lean-toolchain") == leanprover/lean4:v4.33.1 ]]
(cd "$OMA_FC" && lake exe cache get) | tee "$out/cache.log"
tar -czf "$out/pinned-run-setup.tar.gz" -C "$out" platform.txt lean-version.txt
# Never replace or extend the stock checker's internal 1800 s Lean timeout.
# A heartbeat only publishes observed stage/memory; it is outside the checker.
(period=25; while sleep "$period"; do printf 'stock monitor %s ' "$(date -u +%FT%TZ)"; grep '^MemAvailable:' /proc/meminfo; done) &
heartbeat=$!
trap 'kill "$heartbeat" 2>/dev/null || true' EXIT
set +e
./tools/check.sh "$proof" "$out/original-verdict.json" 2>&1 | tee "$out/original-stock.log"
rc=${PIPESTATUS[0]}
set -e
printf '%s\n' "$rc" | tee "$out/original-exit.txt"
if [[ -s "$out/original-verdict.json" ]]; then cat "$out/original-verdict.json"; fi
exit "$rc"
