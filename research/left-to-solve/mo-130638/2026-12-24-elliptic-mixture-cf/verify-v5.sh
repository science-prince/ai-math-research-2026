#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS.v5
lean="${1:-lean}"
kernel() { "$lean" --stdin --threads=1 --trust=0 -DwarningAsError=true; }
audit=$(cat AGMGeneric.lean StockAlignment.lean.part | kernel)
printf '%s\n' "$audit"
test "$(printf '%s\n' "$audit" | grep -Ec 'depends on axioms:|does not depend on any axioms')" = 49
audit2=$(kernel < AGMMixture.lean)
printf '%s\n' "$audit2"
test "$(printf '%s\n' "$audit2" | grep -Ec 'depends on axioms:|does not depend on any axioms')" = 21
audit3=$(
  { printf 'import Lean\n'
    sed -n '/^namespace AGMGeneric$/,/^open scoped BigOperators$/p' stock-parametric-mo-130638.lean.unchecked | sed '$d'
    printf '#print axioms AGMStockAlignment.exact_stock_shape\n'; } | kernel
)
printf '%s\n' "$audit3"
if printf '%s\n%s\n%s\n' "$audit" "$audit2" "$audit3" | grep -E 'sorryAx|ofReduceBool|native_decide'; then exit 2; fi
python3 -B replay5.py
