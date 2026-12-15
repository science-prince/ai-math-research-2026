#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH=.
lean --version
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o Aspect.olean Aspect.lean
echo 'Strict compilation: PASS'
leanchecker -v Aspect
echo 'leanchecker: PASS'
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o Families.olean Families.lean
echo 'Families strict compilation: PASS'
leanchecker -v Families
echo 'Families leanchecker: PASS'
