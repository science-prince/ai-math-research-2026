#!/usr/bin/env bash
# This literal replay needs only a C++20 compiler, Python 3, and gzip.
# All CNFs, positive-hint proofs and patch streams below are supplied.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sha256sum -c ARCHIVE_SHA256SUMS.txt
c++ -std=c++20 -O2 -o "$tmp/census" census_pointed_sts.cc
"$tmp/census" >"$tmp/census.log"
grep -E '^(BASE|AUTOM|EXIT)' census_pointed_sts.actual.log | diff -u - "$tmp/census.log"
c++ -std=c++17 -O2 -o "$tmp/rup" check_lrat_rup.cc
for i in 0 1 2 3 4; do
  gzip -dc "b$i-compact.cnf.gz" >"$tmp/b$i.cnf"
  gzip -dc "b$i-compact.lrat.gz" >"$tmp/b$i.lrat"
  "$tmp/rup" "$tmp/b$i.cnf" "$tmp/b$i.lrat"
done
python3 verify_trade_cnf.py "$tmp/census.log" "$tmp/"b{0,1,2,3,4}.cnf
c++ -std=c++20 -O2 -o "$tmp/puncture" ../puncture/verify_puncture_literal.cc
gzip -dc ../puncture/puncture-ex.patch.gz >"$tmp/ex.patch"
"$tmp/puncture" 0 11 ../puncture/pilot-ex.wit ../puncture/puncture-ex.alt-witness   "$tmp/ex.patch" all <../puncture/pilot-ex.txt
