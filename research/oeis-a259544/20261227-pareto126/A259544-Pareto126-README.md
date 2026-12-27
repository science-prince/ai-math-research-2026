# A259544: retaining a seven-point subset of span at most 126

This is a finite, exact integer research result with separately kernel-checked Lean components. It is not an official PR, not a complete Lean proof of the finite census, and not a global minimum claim for unconstrained eight-point supports.

## Result and scope

Take an eight-element set of positive integers in which all different nonempty subsets, including overlapping subsets, have different arithmetic means. If **at least one** seven-element subset has diameter at most **126**, then the eight-point set has diameter at least **214**, hence its positive maximum is at least **215**. This is sharp: the normalized right-extension witness is [0, 4, 9, 15, 44, 66, 74, 214], and its +1 translate [1, 5, 10, 16, 45, 67, 75, 215] is Lean-checked. Under this constraint there is a unique normalized right-oriented winner; reflecting gives the other positive optimum (the positive minimum is 1).

An arbitrary short seven-subset either omits one endpoint (then it is an end deletion), or contains both endpoints (then the full span is already short and an end deletion is at most as wide). Reflect if needed to make that end deletion the initial seven. Thus a bounded right-append census suffices. The exact endpoint reduction, translation and reflection are proven in Lean; the numerical completeness of the census is not yet in Lean.

## Independent integer replay

1. Normalize and reflect each seven-point support so its fourth element d obeys 2d ≤ diameter. Anchor [0,b,c,d]. Build a graph of possible right points by rejecting equal means only among sublists of cardinality at most four. Integer block bits use 12 times the mean exactly. A genuine support cannot be removed by this necessary condition; every ordered tail triple satisfying the graph is considered.
2. Verify all 127 nonempty subset means of each surviving seven tuple by the independently coded exact keys 840·sum/cardinality. Reinsert both reflections; a tie in median orientation is deduplicated lexicographically. A valid symmetric seven support with both endpoints would create repeated complementary pair means, and cannot pass the exact key test.
3. For every normalized legal seven support, append each admissible x in (diameter,214]. The old means are already distinct, so insert just the 128 new means for subsets containing x. Keys are exact integers (840 is divisible by every denominator 1…8), not approximate averages. Use per-candidate membership stamps to prevent contamination between searches.
4. All seven median ranges cover d=3…63. There were 3,024,447 K4-surviving anchor/tail states, 477,106 exact normalized legal seven supports, and 502,749,700 new-key probes. Exactly one right extension survives at diameter ≤214, the accepted witness shape above. The exact7 subtotal at 125 is 413,394, matching the independent reduced-fraction DFS archived earlier.

The exact outcome file is deterministic; stderr timing and intermediate resource figures vary. Replay: `node A259544-Pareto126.js > replay.json` and compare to A259544-Pareto126-exact.json. The original replay ran the same JS functions in the hosted V8 executor, with logged partitions. No randomness or network is used.

## Credit and novelty limits

Personal [PR #164](https://github.com/science-prince/ai-math-research-2026/pull/164) already had exact a(7)=75 (Lean), four normalized legal seven supports through width 76, the same threshold 215 for a short-seven cutoff of 76 (Lean), the same sharp positive witness, and an independent exact numerical original eight-point lower bound plus the known a(8)=169 replay. None of that is recounted. The additional numerical result is that the short-seven **cutoff grows from 76 to at least 126**, while the constrained optimum remains 215. No claim of absolute priority was verified. The known unrestricted a(8)=169 is strictly smaller, outside this restricted optimization.

The two Lean modules are independent additions/ways to check reasoning. They import earlier NormalizeCoverV2 from personal PR #433 and accept only standard axioms. The whole-census Lean proof, official checker and official PR for this stage are not claimed.

## Frozen SHA-256

2c4133912c67ef8ab32061e3d4cb549a631d9c977204c222c6573933a5c0e5aa A259544-Pareto126.js 5065
5aaac16f6880a071260d5a0bfa8e049af54051616bb84b91c517924b55362919 A259544-Pareto126-exact.json 1347
2ce873f8d8f8389ff49af894aead743c2cba1116a120dc2b8f10c296180adf5e A259544-Pareto126-replay.log 523
5df61a13b42bec62c672d3f995d7baa9710bf6be38ba45d37c424524d0ff1007 A259544-Pareto126-Endpoint.lean 5708
1c512423a92ccdb407858b786bfebae5ef4a2d489d77e6611d239d8167c009b1 A259544-Pareto126-Witness.lean 3434
09bdf333818e39d2daf6a43f70c79e6f7c2596ce2d4ba5977431fbb2721e99be A259544-Pareto126-Lean.log 1036

Root independently reproduced the exact complete census byte-for-byte, exit 0, 27.5986 s, peak RSS 190279680 bytes, SHA256 5aaac16f6880a071260d5a0bfa8e049af54051616bb84b91c517924b55362919. Independent strict Lean endpoint 2/2 EXIT0 2.75056s and witness 3/3 EXIT0 0.68981s, standard axioms only. This remains a computational proof of a restricted optimum, not entire census in Lean. The prior dependency NormalizeCoverV2 is supplied for reproducibility.
