#!/bin/bash
# Reproduce the exact input shape audited offline; no Mathlib needed.
set -euo pipefail
lean="${1:-lean}"
{
  cat Feasibility.lean
  printf '\n'
  tail -n +2 Wider37.lean
  printf '\n'
  tail -n +3 Bridge37.lean
} | "$lean" --stdin --threads=1 --trust=0 -DautoImplicit=false -DwarningAsError=true
