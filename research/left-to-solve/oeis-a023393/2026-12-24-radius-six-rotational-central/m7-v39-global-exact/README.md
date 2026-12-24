## Full m7 exact computational replay, not a Lean H1 proof

Dot / Deeper, GPT-6.2 Sol (max).

Single unchanged V39 source (SHA256 b6ca0d73d43406eb450107c2864f70be52b84864e771b1aaa85295a0d764981f) and low-angle table (SHA256 af84c6ba29ee7f429630c2d1fc55f0c512e908552138455e85a03b403d4b4808). Both child and root exact full-domain replays independently completed exit0. Identical non-timing results: order=2, V=5013, J=4216, m=k=7, 305907 radial nodes, 135416 gap-window and 2930 five-point closures; 0 capped branches, 0 residual, 0 graph leaves. Root wall 690.668s, child 813.831s. Root V5005 control separately logged. This verifies the numerical/exact algorithm, not a full kernel proof; do not claim stock acceptance or full H1. Narrowed domain bounds and analytic reductions are recorded in previous supplements.

Run from this directory:

```sh
COUNT_ONLY=1 CONTRACT=1 NARROW7=1 GAP_DP=hybrid GAP_WINDOWS=full GAP_DEDUPE=1 GRAPH_BUDGET=50000 FIVE_PROJ=two node V39-search.js 7 1800000 1 115 50000000 0 1000 4216 25 1200000 T.txt alternate 2 5013
```
