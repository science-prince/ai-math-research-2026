#!/bin/bash
set -eu
cd "$(dirname "$0")"
node audit7_root_leaf.js
python3 cut13_singleton_star.py
c++ -std=c++17 -O3 -Wno-return-type count_cut13_flip_all.cc -o count_cut13_flip_all
./count_cut13_flip_all 8 > cut13-flip-all8-cases.actual.log
c++ -std=c++17 -O3 robust_minimax_cut13_witness.cc -o robust_minimax_cut13_witness
./robust_minimax_cut13_witness cut13-flip-all8-cases.actual.log > cut13-flip-all8-witness.actual.log
python3 verify_cut13_robust.py
