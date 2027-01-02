#!/usr/bin/env bash
# Run with: bash replay_toft_proof.sh /path/to/cadical
set -euo pipefail
sat=$(realpath "${1:?Provide a CaDiCaL 2.1.2 executable with LRAT output}")
cd "$(dirname "$0")"
c++ -std=c++17 -O3 check_lrat_rup.cc -o check_lrat_rup
python3 toft_decompose_sat.py
for s in toft-311 toft-113 toft-221 toft-122; do
  rc=0
  "$sat" -t 35 -q --no-binary --lrat "$s.cnf" "$s.lrat" || rc=$?
  test "$rc" = 20
  ./check_lrat_rup "$s.cnf" "$s.lrat"
done
sha256sum -c toft-proof-digests.txt
python3 replay_deletion_witnesses.py
