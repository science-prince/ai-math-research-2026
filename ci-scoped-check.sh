#!/usr/bin/env bash
set -Eeuo pipefail
export GIT_TERMINAL_PROMPT=0
export PATH="$HOME/.elan/bin:$PATH"
ROOT="$PWD"
RESULT="$ROOT/ci-results"
mkdir -p "$RESULT"
BASE=2e867b9b0f64fc5e7d367519e317d59f789095a0
CANDIDATE_SHA=798a2b881ab0c73b7c67d280469f3fd339b5bed1ca5f5c468acd8990031fd1aa
trap 'rc=$?; printf "RUN_EXIT=%s\n" "$rc" | tee "$RESULT/job-exit.txt"; exit "$rc"' EXIT
echo "SCOPED MATHLIB VALIDATION ONLY — not an official OMA solution"
sha256sum "$ROOT/ci-scoped-candidate.lean"
test "$(sha256sum "$ROOT/ci-scoped-candidate.lean" | cut -d' ' -f1)" = "$CANDIDATE_SHA"
work="$(mktemp -d)"
OMA="$work/oma"
FC="$work/fc"
mkdir -p "$OMA" "$FC"
git -C "$OMA" init -q
git -C "$OMA" remote add origin https://github.com/lefttosolve2/open-math-agents.git
git -C "$OMA" config remote.origin.promisor true
git -C "$OMA" config remote.origin.partialclonefilter blob:none
git -C "$OMA" fetch --depth 1 --filter=blob:none origin "$BASE"
git -C "$OMA" sparse-checkout init --no-cone
git -C "$OMA" sparse-checkout set --no-cone /data/catalog.json
git -C "$OMA" checkout -q --detach FETCH_HEAD
test "$(git -C "$OMA" rev-parse HEAD)" = "$BASE"
FC_COMMIT="$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["meta"]["upstreamCommit"])' "$OMA/data/catalog.json")"
printf '%s\n' "$FC_COMMIT" > "$RESULT/formal-conjectures-commit.txt"
git -C "$FC" init -q
git -C "$FC" remote add origin https://github.com/google-deepmind/formal-conjectures.git
git -C "$FC" fetch -q --depth 1 origin "$FC_COMMIT"
git -C "$FC" checkout -q FETCH_HEAD
test "$(git -C "$FC" rev-parse HEAD)" = "$FC_COMMIT"
if [ ! -x "$HOME/.elan/bin/lake" ]; then
  curl -fLsS --max-time 60 https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o "$work/elan-init.sh"
  sh "$work/elan-init.sh" -y --default-toolchain none
fi
cd "$FC"
lake env lean --version | tee "$RESULT/lean-version.txt"
lake exe cache get
cp "$ROOT/ci-scoped-candidate.lean" "$FC/OddSigmaFullBridgeV3.lean"
set +e
timeout --signal=TERM --kill-after=10s 1200s /usr/bin/time -v lake env lean -j1 --trust=0 -M6000 -DwarningAsError=true -o "$RESULT/OddSigmaFullBridgeV3.olean" "$FC/OddSigmaFullBridgeV3.lean" >"$RESULT/lean.log" 2>&1
rc=$?
set -e
export LEAN_EXIT="$rc" CANDIDATE_SHA RESULT ROOT
python3 -I - <<'PY'
import pathlib,os,re,json,hashlib
p=pathlib.Path(os.environ["RESULT"]); src=pathlib.Path(os.environ["ROOT"])/"ci-scoped-candidate.lean"
log=(p/"lean.log").read_text(errors="replace")
expected=set(re.findall(r"^#print axioms (\S+)",src.read_text(),re.M))
audits={n:re.findall(r"[\w.]+",a) for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log)}
audits.update({n:[] for n in re.findall(r"'([^']+)' does not depend on any axioms",log)})
obj=p/"OddSigmaFullBridgeV3.olean"
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
rc=int(os.environ["LEAN_EXIT"])
ok=rc==0 and len(expected)==18 and set(audits)==expected and obj.exists() and all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in audits.values())
d={"scope":"strict standalone Mathlib cofactor bridge; not official stock proof","exit":rc,"accepted":ok,"source_sha256":sha(src),"expected":sorted(expected),"audits":audits,"object_sha256":sha(obj) if obj.exists() else None,"log_sha256":sha(p/"lean.log"),"log_tail":log[-18000:]}
(p/"verdict.json").write_text(json.dumps(d))
print(json.dumps(d))
raise SystemExit(0 if ok else 1)
PY
echo SCOPED_ACCEPTED
