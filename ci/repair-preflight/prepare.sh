#!/bin/bash
set -euo pipefail
b=/tmp/repair-ci-20261223
mkdir -p "$b/project" "$b/candidates" "$b/results"
cat ci/repair-preflight/pack-*.b64 | base64 -d > "$b/candidates.zip"
printf "%s %s\n" 35234430d1954aa406771c5181c64b6568e348417310da363a4716a10f1cf8d8 "$b/candidates.zip" | sha256sum -c -
python3 - "$b/candidates.zip" "$b/candidates" <<'PY'
import sys,zipfile
with zipfile.ZipFile(sys.argv[1]) as z:z.extractall(sys.argv[2])
PY
cp ci/repair-preflight/verify.py "$b/verify.py"
p="$b/project"
cd "$p"
git init -q
git remote add origin https://github.com/lefttosolve2/open-math-agents.git
git config remote.origin.promisor true
git config remote.origin.partialclonefilter blob:none
git sparse-checkout init --no-cone
git sparse-checkout set --no-cone /tools/ /data/catalog.json /data/extra.json /data/extra2.json /data/extra3.json.gz /reductions/OeisA259667.conjecture_1.R3.lean /statements/oeis-a000079.lean /reductions/oeis-a000079.R1.lean /reductions/oeis-a000079.R1.H4.R1.lean /proofs/oeis-a000079.R1.H4.R1.H1.lean /statements/oeis-a271671.lean /proofs/oeis-a271671.lean /statements/oeis-a108068.lean /proofs/oeis-a108068.lean
timeout 300 git -c protocol.version=2 fetch --no-tags --depth=1 --filter=blob:none origin 27e49af5d5533844ff8ac2ad2115b78a694ce4c8
timeout 240 git checkout --detach FETCH_HEAD
test "$(git rev-parse HEAD)" = 27e49af5d5533844ff8ac2ad2115b78a694ce4c8
f="$p/.oma/formal-conjectures";mkdir -p "$f"
git -C "$f" init -q
git -C "$f" remote add origin https://github.com/google-deepmind/formal-conjectures.git
timeout 240 git -C "$f" fetch --depth=1 --no-tags origin 9097e2f90e66d2f6244209cb1c07f7120d17ec53
git -C "$f" checkout -q --detach FETCH_HEAD
test "$(git -C "$f" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(cat "$f/lean-toolchain")" = leanprover/lean4:v4.33.1
curl -fLsS --connect-timeout 20 --max-time 600 https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst -o "$b/lean.tar.zst"
printf '%s %s\n' 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235 "$b/lean.tar.zst" | sha256sum -c -
if ! command -v zstd >/dev/null; then sudo apt-get update -qq; sudo apt-get install -y zstd; fi
mkdir -p "$b/lean";tar --zstd -xf "$b/lean.tar.zst" --strip-components=1 -C "$b/lean"
export PATH="$b/lean/bin:$PATH"
lean --version
(cd "$f" && timeout 1200 lake exe cache get)
echo OFFICIAL_CI_READY
