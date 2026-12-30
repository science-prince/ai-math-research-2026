#!/usr/bin/env bash
# Isolated verification only. No submission, no credentials, no paid resource.
set -euo pipefail
ROOT=$(pwd)
DIR="$ROOT/ci/wider-short-20261230"
mkdir -p "$DIR/verdicts"
cd "$DIR"
python3 --version
python3 -c 'import sys; assert sys.version_info >= (3, 10)'
sha256sum -c SHA256SUMS
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT
export GIT_HTTP_LOW_SPEED_LIMIT=1 GIT_HTTP_LOW_SPEED_TIME=90
if ! command -v zstd >/dev/null; then sudo apt-get update -qq; sudo apt-get install -y zstd; fi
curl -fsSL --max-time 360 -o "$WORK/lean.tar.zst" https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
printf '%s  %s\n' 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235 "$WORK/lean.tar.zst" | sha256sum -c
tar --zstd -xf "$WORK/lean.tar.zst" -C "$WORK"
rm "$WORK/lean.tar.zst"
export PATH="$WORK/lean-4.33.1-linux/bin:$PATH"
lean --version
OMA="$WORK/oma"
git init -q "$OMA"
git -C "$OMA" remote add origin https://github.com/lefttosolve2/open-math-agents.git
git -C "$OMA" config remote.origin.promisor true
git -C "$OMA" config remote.origin.partialclonefilter blob:none
git -C "$OMA" config core.sparseCheckout true
git -C "$OMA" config core.sparseCheckoutCone false
printf '/tools/\n/data/catalog.json\n/reductions/\n/statements/\n' > "$OMA/.git/info/sparse-checkout"
git -C "$OMA" fetch --depth 1 --filter=blob:none origin e6fe8c84e9b3ed369b87b0af465130b40db90468
git -C "$OMA" checkout -q --detach FETCH_HEAD
test "$(git -C "$OMA" rev-parse HEAD)" = "e6fe8c84e9b3ed369b87b0af465130b40db90468"
echo "OMA_SNAPSHOT=$(git -C "$OMA" rev-parse HEAD)"
test "$(git -C "$OMA" hash-object tools/check.sh)" = d399e72ec239fd59ca92b7bc720d42580d471c12
printf "CHECKER_BLOB=d399e72ec239fd59ca92b7bc720d42580d471c12\n"
FC_PIN=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["meta"]["upstreamCommit"])' "$OMA/data/catalog.json")
test "$FC_PIN" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
FC="$WORK/formal-conjectures"
git init -q "$FC"
git -C "$FC" remote add origin https://github.com/google-deepmind/formal-conjectures.git
git -C "$FC" fetch --depth 1 origin "$FC_PIN"
git -C "$FC" checkout -q --detach FETCH_HEAD
test "$(git -C "$FC" rev-parse HEAD)" = "$FC_PIN"
echo "FC_PIN=$FC_PIN TOOLCHAIN=$(cat "$FC/lean-toolchain")"
git -C "$FC" diff --quiet HEAD -- '*.lean'
(cd "$FC" && timeout 20m lake exe cache get)
mkdir -p "$OMA/proofs"
rc=0
mapfile -t manifest_paths < <(awk '{print $2}' "$DIR/SHA256SUMS")
for rel in "${manifest_paths[@]}"; do
  f="$DIR/$rel"
  name=$(basename "$f")
  echo "===== $name ====="
  # Reuse exact baseline content already fetched before the rate-limit cooldown.
  # Hash the cached bytes and compare with the actual pinned upstream tree entry.
  # This does not fetch any new upstream content or change the original checker.
  BASELINE_SRC="$DIR/baselines/$name"
  BASELINE=$(git -C "$OMA" rev-parse "HEAD:proofs/$name")
  echo "BASELINE_BLOB=$BASELINE"
  case "$name" in
    Arxiv.2605.12342.conjecture_1.variants.rank_3_3.lean) test "$BASELINE" = e477d136ab36e154d813f77a0028b8d2ab97a96d ;;
    Green42.green_42.variants.dimension_one.lean) test "$BASELINE" = 0420952408402b3ac15c1c19c48dd00185742173 ;;
    Erdos131.erdos_131.variants.elrss.lean) test "$BASELINE" = e19dc282b7691d0505ec45e38644619360827f65 ;;
    *) exit 2 ;;
  esac
  test "$(git -C "$OMA" hash-object "$BASELINE_SRC")" = "$BASELINE"
  cp "$BASELINE_SRC" "$WORK/old.lean"
  python3 "$OMA/tools/prooflen.py" "$WORK/old.lean" "$f" | tee "$DIR/verdicts/$name.length.txt"
  grep -q '^shorter ' "$DIR/verdicts/$name.length.txt"
  # Owner's 10% canonical shortening requirement is stricter than upstream's 5%.
  awk '{ exit !($2 * 10 <= $3 * 9) }' "$DIR/verdicts/$name.length.txt"
  python3 "$OMA/tools/prooflen.py" --check-headers "$WORK/old.lean" "$f"
  cp "$f" "$OMA/proofs/$name"
  result="$DIR/verdicts/$name.json"
  LIMIT=15m
  if [[ "$name" == Arxiv.2605.12342.conjecture_1.variants.rank_3_3.lean ]]; then LIMIT=18m; fi
  # Actual upstream checker, unmodified. Its own exit/guard/axiom verdict is recorded.
  echo "CHECK_SHA=$(sha256sum "$OMA/proofs/$name" | cut -d' ' -f1)"
  # tee preserves the real checker stdout/stderr as an independent artifact.
  set +e
  (cd "$OMA" && OMA_FC="$FC" timeout --kill-after=15s "$LIMIT" bash tools/check.sh "proofs/$name" "$result") 2>&1 | tee "$DIR/verdicts/$name.console.log"
  status=${PIPESTATUS[0]}
  set -e
  printf 'BASELINE_BLOB=%s\nCHECK_SHA=%s\nSTOCK_CHECK_EXIT=%s\n' "$BASELINE" "$(sha256sum "$OMA/proofs/$name" | cut -d' ' -f1)" "$status" | tee "$DIR/verdicts/$name.status.txt"
  if [ -f "$result" ]; then cat "$result"; else echo "NO_VERDICT"; fi
  if [ "$status" -ne 0 ]; then rc=1; fi
done
exit "$rc"
