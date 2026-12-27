#!/usr/bin/env bash
set -Eeuo pipefail
export GIT_TERMINAL_PROMPT=0
export PATH="$HOME/.elan/bin:$PATH"
ROOT="$PWD"; RESULT="$ROOT/ci-results"; mkdir -p "$RESULT"
# Reuse the already identified exact Formal Conjectures commit, rather than
# refetching OMA's large catalogue for standalone Mathlib checks.
FC_COMMIT=9097e2f90e66d2f6244209cb1c07f7120d17ec53
trap 'rc=$?; printf "RUN_EXIT=%s\n" "$rc" | tee "$RESULT/job-exit.txt"; exit "$rc"' EXIT
echo "Three standalone scoped Mathlib checks, not official OMA proofs"
printf '%s\n' "$FC_COMMIT" > "$RESULT/formal-conjectures-commit.txt"
work="$(mktemp -d)"; FC="$work/fc"; mkdir -p "$FC"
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
overall=0
verify() {
  local file="$1" name="$2" expected_sha="$3" expected_count="$4" rc resultdir
  resultdir="$RESULT/$name"
  mkdir -p "$resultdir"
  test "$(sha256sum "$ROOT/$file" | cut -d' ' -f1)" = "$expected_sha"
  cp "$ROOT/$file" "$FC/$name.lean"
  set +e
  timeout --signal=TERM --kill-after=10s 450s /usr/bin/time -v lake env lean -j1 --trust=0 -M6000 -DwarningAsError=true -o "$resultdir/$name.olean" "$FC/$name.lean" >"$resultdir/lean.log" 2>&1
  rc=$?
  set -e
  LEAN_EXIT="$rc" EXPECTED_COUNT="$expected_count" RESULTDIR="$resultdir" SOURCE="$FC/$name.lean" TEST_NAME="$name" python3 -I - <<'PY'
import pathlib,os,re,json,hashlib
p=pathlib.Path(os.environ["RESULTDIR"]); src=pathlib.Path(os.environ["SOURCE"]); name=os.environ["TEST_NAME"]
log=(p/"lean.log").read_text(errors="replace")
expected=set(re.findall(r"^#print axioms (\S+)",src.read_text(),re.M))
audits={n:re.findall(r"[\w.]+",a) for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log)}
audits.update({n:[] for n in re.findall(r"'([^']+)' does not depend on any axioms",log)})
obj=p/(name+".olean")
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
rc=int(os.environ["LEAN_EXIT"])
ok=rc==0 and len(expected)==int(os.environ["EXPECTED_COUNT"]) and set(audits)==expected and obj.exists() and all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in audits.values())
d={"scope":"strict standalone Mathlib verification; not official stock proof","name":name,"exit":rc,"accepted":ok,"source_sha256":sha(src),"expected":sorted(expected),"audits":audits,"object_sha256":sha(obj) if obj.exists() else None,"log_sha256":sha(p/"lean.log"),"log_tail":log[-18000:]}
(p/"verdict.json").write_text(json.dumps(d))
print(json.dumps(d))
PY
  if ! python3 -I -c 'import json,sys; assert json.load(open(sys.argv[1]))["accepted"]' "$resultdir/verdict.json"; then overall=1; fi
}
verify ci-scoped-candidate.lean OddSigmaFullBridgeV4 ee8d4850530672bd6371c03ec59efbd17a8649797fbcf39c74f04c3b41f538e7 18
verify OddSigmaA38MathlibV2.lean OddSigmaA38MathlibV2 7a2e3563e3e4911bc514e975c7a73f6c7cf45bb616a84dde2d8d82ec399a9165 24
verify OddSigmaFamily77FiveV2.lean OddSigmaFamily77FiveV2 67830f02cf6095f3056883d52435d8acde0c0e33ac4cd9f7a8fde7e0e19a95a2 31
exit "$overall"
