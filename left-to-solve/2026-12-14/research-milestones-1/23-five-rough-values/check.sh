#!/bin/sh
set -eu
export LEAN_PATH=.
lean --version
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o RoughFive.olean RoughFive.lean
leanchecker -v RoughFive
python3 -IB verify.py
