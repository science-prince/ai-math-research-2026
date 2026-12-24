#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if [[ -z ${LEAN:-} ]]; then
  if [[ -x ../toolchain/lean-4.33.1-linux/bin/lean ]]; then
    LEAN="$(realpath ../toolchain/lean-4.33.1-linux/bin/lean)"
  else
    LEAN="$(command -v lean)"
  fi
fi
: "${CXX:=g++}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
sha256sum -c SHA256SUMS
"$LEAN" --version | grep -F 'version 4.33.1'
opts=(--threads=1 --trust=0 -DautoImplicit=false -DwarningAsError=true)
export LEAN_PATH="$T"
"$LEAN" "${opts[@]}" Window.lean > "$T/WINDOW.log"
"$LEAN" "${opts[@]}" -o "$T/Greedy.olean" Greedy.lean > "$T/GREEDY.log"
"$LEAN" "${opts[@]}" -o "$T/Routes.olean" Routes.lean > "$T/ROUTES.log"
"$LEAN" "${opts[@]}" Bound.lean > "$T/BOUND.log"
for tag in WINDOW GREEDY ROUTES BOUND; do
  cmp "$tag.log" "$T/$tag.log"
done
python3 -I -B - "$T" <<'PY'
from pathlib import Path
import re,sys
base=Path(sys.argv[1])
allowed={"propext","Classical.choice","Quot.sound"}
n=0
for file in ("WINDOW","GREEDY","ROUTES","BOUND"):
    for line in (base/(file+".log")).read_text().splitlines():
        match=re.fullmatch(r"'([^']+)' (depends on axioms: \[(.+)\]|does not depend on any axioms)",line)
        assert match, line
        ax=set(match[3].split(", ")) if match[3] else set()
        assert ax <= allowed, (match[1],ax)
        n+=1
assert n==44,n
print(f"Lean: {n} strict declarations, standard axioms only")
PY
"$CXX" -std=c++20 -O3 -Wall -Wextra -Werror explore.cpp -o "$T/explore"
"$CXX" -std=c++20 -O3 -Wall -Wextra -Werror replay.cpp -o "$T/replay"
"$T/explore" > "$T/MIXED.log"
"$T/replay" > "$T/AGES.log"
cmp MIXED.log "$T/MIXED.log"
cmp AGES.log "$T/AGES.log"
"$T/explore" --binary-graph | sha256sum > "$T/MIXED-GRAPH.log"
"$T/replay" --binary-graph | sha256sum > "$T/AGES-GRAPH.log"
cmp MIXED-GRAPH.log "$T/MIXED-GRAPH.log"
cmp AGES-GRAPH.log "$T/AGES-GRAPH.log"
cmp "$T/MIXED-GRAPH.log" "$T/AGES-GRAPH.log"
cat "$T/AGES.log"
echo "Two complete graph digests match:"
cat "$T/AGES-GRAPH.log"
