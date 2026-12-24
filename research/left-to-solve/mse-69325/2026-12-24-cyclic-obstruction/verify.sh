#!/usr/bin/env bash
# Reproduce all finite exclusions using only Lean 4.33.1, Python 3.10+
# and a C++20 compiler. No downloads. The heuristic programs do not run.
set -euo pipefail
export LC_ALL=C
HERE="$(cd "$(dirname "$0")" && pwd)"
LEAN_BIN="${LEAN_BIN:-lean}"
LEAN_BIN="$(command -v "$LEAN_BIN")"
"$LEAN_BIN" --version | grep -E 'version 4\.33\.1([ ,]|$)'
TMP="$(mktemp -d)"
trap 'rm -rf -- "$TMP"' EXIT
cp -- "$HERE"/*.py "$HERE"/*.cpp "$HERE"/CyclicBounds.lean "$TMP"/
cd "$TMP"
"$LEAN_BIN" --threads=1 --trust=0 -DautoImplicit=false -DwarningAsError=true --stdin < CyclicBounds.lean > LEAN.log
test "$(wc -l < LEAN.log)" -eq 21
if grep -E 'sorryAx|Lean.ofReduceBool|native_decide|error:|warning:' LEAN.log; then exit 1; fi
cmp LEAN.log "$HERE/LEAN.log"
echo "Lean: 21 strict axiom reports match."
for s in profiles48 profiles35-seven cyclic48 cyclic48-short3 cyclic35-seven \
   replay_residues replay_regular_rank2 rank2_fixed rank2_short3 rank2_four; do
  "${CXX:-g++}" -std=c++20 -O3 "$s.cpp" -o "$s"
done
python3 profiles35.py > profiles35.log
python3 incidence.py > incidence.log
python3 - <<'PY'
from pathlib import Path
from ast import literal_eval
with open("incidence.tsv","w") as output:
 for row in Path("incidence.log").read_text().splitlines():
  if row.startswith("(("):
   a=literal_eval(row.split(") (",1)[0]+")")
   assert len(a)==5 and all(len(r)==5 for r in a)
   print(*sum(a,()),file=output)
PY
./profiles48 > profiles48.tsv 2> profiles48.log
./profiles35-seven > profiles35-seven.tsv 2> profiles35-seven.log
python3 replay_profiles.py | tee PROFILES-INDEPENDENT.log
cmp PROFILES-INDEPENDENT.log "$HERE/PROFILES-INDEPENDENT.log"
./cyclic48 < incidence.tsv > cyclic48.log
./cyclic48-short3 < profiles48.tsv > cyclic48-short3.log
./cyclic35-seven < profiles35-seven.tsv > cyclic35-seven.log
test "$(grep -c '^none' cyclic48.log)" -eq 10
test "$(grep -c '^none' cyclic48-short3.log)" -eq 225
test "$(grep -c '^none' cyclic35-seven.log)" -eq 906
if grep -E '^FOUND' cyclic48.log cyclic48-short3.log cyclic35-seven.log; then exit 1; fi
(
 ./replay_residues 48-fixed < incidence.tsv
 ./replay_residues 48-short3 < profiles48.tsv
 ./replay_residues 35-seven < profiles35-seven.tsv
) | tee RESIDUES-INDEPENDENT.log
cmp RESIDUES-INDEPENDENT.log "$HERE/RESIDUES-INDEPENDENT.log"
./rank2_fixed < incidence.tsv > rank2_fixed.log
./rank2_short3 < profiles48.tsv > rank2_short3.log
test "$(grep -c '^none' rank2_fixed.log)" -eq 10
test "$(grep -c '^none' rank2_short3.log)" -eq 225
if grep -E '^FOUND' rank2_fixed.log rank2_short3.log; then exit 1; fi
(
 ./replay_regular_rank2 48-fixed < incidence.tsv
 ./replay_regular_rank2 48-short3 < profiles48.tsv
) | tee RANK2.log
cmp RANK2.log "$HERE/RANK2.log"
python3 rank2_shortprofiles.py | tee RANK2-SHORTS.log
cmp RANK2-SHORTS.log "$HERE/RANK2-SHORTS.log"
python3 rank2_four_profiles.py | tee RANK2-PROFILES.log
cmp RANK2-PROFILES.log "$HERE/RANK2-PROFILES.log"
(
 ./rank2_four 1 < rank2-four-1.tsv
 ./rank2_four 2 < rank2-four-2.tsv
) | tee RANK2-FOUR.log
cmp RANK2-FOUR.log "$HERE/RANK2-FOUR.log"
python3 replay_rank2_four.py | tee RANK2-FOUR-INDEPENDENT.log
cmp RANK2-FOUR-INDEPENDENT.log "$HERE/RANK2-FOUR-INDEPENDENT.log"
for f in profiles35-fixed.tsv profiles35-short2.tsv incidence.tsv profiles48.tsv profiles35-seven.tsv rank2-four-1.tsv rank2-four-2.tsv; do
  cmp "$f" "$HERE/$f"
done
echo "PASS: all scoped profile, residue and Lean checks."
