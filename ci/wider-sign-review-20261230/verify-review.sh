#!/usr/bin/env bash
# Isolated verification only. No submission, no credentials, no paid resource.
set -euo pipefail
ROOT=$(pwd)
DIR="$ROOT/ci/wider-sign-review-20261230"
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
printf '/tools/\n/data/catalog.json\n/reductions/oeis-a369713.R2.lean\n/statements/oeis-a369713.lean\n' > "$OMA/.git/info/sparse-checkout"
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
# Separate strict proof verification for review evidence. The official checker is unchanged;
# the step-disproof submission gate is not enabled, so we do NOT fabricate a stock verdict.
test "$(git -C "$OMA" hash-object reductions/oeis-a369713.R2.lean)" = d72cd114e50d2081955657e4d93dc8fd66e1b7fa
test "$(git -C "$OMA" hash-object statements/oeis-a369713.lean)" = f5d762b0f92197dfcb9c6e8278d83545c0d791d5
test "$(git -C "$OMA" hash-object tools/oma_guard.lean)" = b706f59bb5a3532a0bbff16dc0ca4003d4095aa2
if git -C "$OMA" cat-file -e HEAD:tools/step-disproofs-enabled 2>/dev/null; then echo "Official gate has changed; stop for re-evaluation"; exit 2; fi
echo "REVIEW_ONLY_STEP_DISPROOF_GATE_DISABLED"
echo "PARENT_R2_BLOB=d72cd114e50d2081955657e4d93dc8fd66e1b7fa"
echo "STATEMENT_BLOB=f5d762b0f92197dfcb9c6e8278d83545c0d791d5"
echo "GUARD_BLOB=b706f59bb5a3532a0bbff16dc0ca4003d4095aa2"
cd "$FC"
mkdir -p OMAReductions OMAStatements N67Review
cp "$OMA/reductions/oeis-a369713.R2.lean" OMAReductions/R_oeis_a369713_R2.lean
cp "$OMA/statements/oeis-a369713.lean" OMAStatements/S_oeis_a369713.lean
cp "$DIR"/N67Review/*.lean N67Review/
cat >> lakefile.toml <<'TOML'

[[lean_lib]]
name = "OMAStatements"
globs = ["OMAStatements.+"]
leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }
[[lean_lib]]
name = "OMAReductions"
globs = ["OMAReductions.+"]
leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }
TOML
# Compile exact upstream parent via normal package build.
set +e
timeout 15m lake build OMAReductions.R_oeis_a369713_R2 2>&1 | tee "$DIR/verdicts/upstream-build.log"
rc=${PIPESTATUS[0]}
set -e
echo "UPSTREAM_BUILD_EXIT=$rc"
test "$rc" = 0
mkdir -p .lake/build/lib/lean/N67Review
# Compile the numeric Core and all chunks individually; every consumed .olean is built in this
# fresh job. Append trusted audit to each private chunk copy, without changing mathematical declarations.
set +e
timeout 3m lake env lean -o .lake/build/lib/lean/N67Review/Core.olean N67Review/Core.lean 2>&1 | tee "$DIR/verdicts/Core.log"
rc=${PIPESTATUS[0]}
set -e
echo "CORE_EXIT=$rc"
test "$rc" = 0
sha256sum .lake/build/lib/lean/N67Review/Core.olean
for j in $(seq 0 40); do
  name="Chunk$j"
  file="N67Review/$name.lean"
  printf '\n#print axioms N67Sign.checked%s\n' "$j" >> "$file"
  set +e
  timeout 150s lake env lean -o ".lake/build/lib/lean/N67Review/$name.olean" "$file" 2>&1 | tee "$DIR/verdicts/$name.log"
  rc=${PIPESTATUS[0]}
  set -e
  echo "CHUNK_$j EXIT=$rc"
  test "$rc" = 0
  grep -Eq "^'N67Sign.checked$j' (does not depend on any axioms|depends on axioms: \[propext\])" "$DIR/verdicts/$name.log"
  sha256sum ".lake/build/lib/lean/N67Review/$name.olean"
done
echo "ALL_41_CHUNKS_KERNEL_PASS"
# Stage exact Main mathematical source with upstream statement guard, inserted after imports as
# documented by the checker. The trusted guard source is unmodified and its blob is pinned above.
echo "MAIN_SOURCE_SHA=$(sha256sum "$DIR/StrictReviewMain.lean" | cut -d' ' -f1)"
python3 -I - "$DIR/StrictReviewMain.lean" "$OMA/tools/oma_guard.lean" <<'PY'
import sys
from pathlib import Path
s=Path(sys.argv[1]).read_text(); g=Path(sys.argv[2]).read_text()
assert g.startswith('import Lean\n')
lines=s.splitlines(keepends=True)
i=0
while i<len(lines) and lines[i].startswith('import '): i+=1
assert i==42
out=''.join(lines[:i])+g[len('import Lean\n'):]+'\n'+''.join(lines[i:])+ '\n#oma_guard disproof OMA.disproof OMA.R_oeis_a369713_R2.H1\n#print axioms _root_.OMA.disproof\n'
Path('StrictReviewMain.lean').write_text(out)
PY
set +e
timeout --kill-after=15s 22m lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false StrictReviewMain.lean 2>&1 | tee "$DIR/verdicts/StrictReviewMain.log"
rc=${PIPESTATUS[0]}
set -e
echo "STRICT_REVIEW_LEAN_EXIT=$rc"
test "$rc" = 0
python3 -I - "$DIR/verdicts/StrictReviewMain.log" <<'PY' | tee "$DIR/verdicts/final.txt"
import sys,re
s=open(sys.argv[1]).read().splitlines()
assert any(x.strip() == 'OMA guard: ok' for x in s), 'No exact target guard'
r=[x.strip() for x in s if x.startswith("'OMA.disproof' depends on axioms: ") or x.strip()=="'OMA.disproof' does not depend on any axioms"]
assert len(r)==1,r
if 'depends on axioms: [' in r[0]:
    names={x.strip() for x in r[0].split('[',1)[1].rstrip(']').split(',')}
    assert names <= {'propext','Classical.choice','Quot.sound'},names
print('STRICT_REVIEW_EXACT_TARGET_AND_AXIOMS_OK')
print(r[0])
print('NOT A STOCK OR OFFICIAL SUBMISSION VERDICT')
PY
