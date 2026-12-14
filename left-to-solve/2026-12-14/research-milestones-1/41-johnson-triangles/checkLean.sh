#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH=.
lean --version
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o K8Rotation.olean K8Rotation.lean
echo 'Lean strict compile: PASS'
leanchecker -v K8Rotation
echo 'leanchecker: PASS'
