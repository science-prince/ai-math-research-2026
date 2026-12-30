# Period-120 phase-witness prefilter design and engineering pilot

**Status:** No new prime or exponent coverage, no new kernel-checked grid slots, and no official submission. The full finite range was already independently covered by the two external algorithms. The latest published complete Lean sample remains the first 64 grid slots.

See [the mathematical deletion rule and design](PhaseWitness750-Design.md). A witnessed small period (120h) with (h=1,2,3) certifies that the given residue (e\bmod120) cannot extend to any exponent if all h local tests fail for one auxiliary modulus. The mathematical proof reuses the exact admitted modular lift; the [Lean checker](CubicPhaseWitness750.DRAFT.lean) is intentionally **uncompiled**, not a replacement for the functioning checked code.

Two 1024-slot already-covered slices, first base 25 and 421850425, have 724 and 340 prefix residue–base pairs. Applying the new proposed prefilter with h≤3 leaves 50 and 12 pairs respectively, as verified externally. The catalogue counts 59,252 sparse rejection entries and 71,552 local-image checks in total, independent of the q sweep. The comparison with a full constraint-cluster join did not support adopting that route first.

Actual Node.js results are preserved in their respective raw logs. To reproduce the bounded design pilots:

```sh
node PhaseWitness750-Pilot.js
node PhaseWitness750-Catalog.js
node PhaseWitness750-Pools.js
node PhaseWitness750-ClusterComparison.js
```

No solver timing estimate for the full Lean proof is based on these duplicate samples.

* `PhaseWitness750-Design.md`: `eb390b74805498ccc1aa4d7308ce27c1ed48aa33a87685b732213d7cbb4b3dd1`
* `PhaseWitness750-Pilot.js`: `61f3313d7b43407f63fc1d9d84d7395a852fb84f59bdeb7017493ddb0cfb1ea9`
* `PhaseWitness750-Pilot.actual.log`: `ffc8d38091d1339696709bf8d81d4b0438a282e3f22c03236cd6cbf452f35a85`
* `PhaseWitness750-ClusterComparison.js`: `64b08da228ca596402f2edeb38ddbfd311c4f2279b497b45e0179a761bf7106e`
* `PhaseWitness750-ClusterComparison.actual.log`: `0e3bf0ab12ee7b262b297c1ded760d62a134449ca05b1436181acc9230d2dc3b`
* `PhaseWitness750-Catalog.js`: `c6a35feb80db4286ccce98f1f88758a55333d3f0528b19b99ebde654ab85d3ce`
* `PhaseWitness750-Catalog.actual.log`: `8b6ef98038a34dbb6a20fc06af08593aaae7a6c22b95db537ae7a19e1737cea2`
* `PhaseWitness750-Pools.js`: `e7fcbe27d4d821254fcbb811698158b2f4cf5aba580baa7e782e5c6b584845b4`
* `PhaseWitness750-Pools.actual.log`: `79114ccd0149daf5524c27be6d413ce33f6c75bf14ea66973fefda9dc132bf94`
* `CubicPhaseWitness750.DRAFT.lean`: `dccb27c766ee40d6b47c1ff66d2ae5f91142452ba0d533dbf77546c2e1cabb90`

Credit: science-prince / dot + GPT-6.2 Sol (Max).
