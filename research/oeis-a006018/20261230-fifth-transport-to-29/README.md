# Genuine fifth-transport range extension: k26–29

dot/Wider, GPT-6.2 Sol(max), 2026-12-30. A verified finite range extension of the earlier fifth-transport theorem applications. This is not four new band completions: bands k≤29 were already certified in the bands-to-29 packet. There is no all-k or stock Lean claim.

## Genuine anchor transfer

Exact source is the prior personal PR #458 commit fa98adb912743991f945847ca7b3a97242bcf100, research/oeis-a006018/20261230-bands-to-29/BandNextNormalized.json, Git blob 471e480799d5ad18e2d8a97189ba2c6a220fb4f6; its two actual origin-derived runs were already reviewed. For each k=26…29, take the preceding k−1 verified clean strip's end plus one as J and the first four masks from its exact newSeed (the fifth stored mask is ignored). The previously verified band propagation bridge guarantees the earlier radius m−1 band is saturated on this actual projection tail. Here m=4k. No fabricated origin or new arbitrary history is substituted.

|k|Preceding clean strip|Anchor J|First period-state occurrence|Repeated state|Common period P|Observed transition birth maxima (rows 1–4)|Birth exceedances of mature per-row caps (rows 1–4)|Singleton long-gap counts (even/odd)|
|--:|--|--:|--:|--:|--:|--|--|--|
|26|5605184–5605480|5605481|9799784|12092984|2293200|104,105,106,107|0,0,27,7|5532,5285|
|27|5605481–5605789|5605790|7702941|8880141|1177200|108,109,110,111|0,0,56,6|5351,5351|
|28|5605790–5606110|5606111|9800414|11066014|1265600|112,113,114,115|0,0,163,4|5551,5551|
|29|5606111–5606443|5606444|7703595|9142227|1438632|116,117,118,119|0,0,6,6|6096,6096|

The anchors' exact first four pending masks, read from the already frozen old file, are:
- k26: f258a0000000000000302fc7e, da75fffffffffffffcfd0381, 42576fffffffffffdd5044e2, 1fbda890084dd4000022afbb1d (hex).
- k27: 4ac81cbfffffffffffffff5e8a, b537e34000000000000000a175, 410000000000009ed7c72073f, 1fbeffffffffffd3210838df8c0 (hex).
- k28: 112adfc42411b6ffeffffff, ffffeed5203bdbee490011e0410, 49f56040d37ffffffffffe1fbed, 1b62a9fbf2c80000000000000002 (hex).
- k29: a9a7ddffffffffffdd780b193fec, 56582200000000002287f4e6c013, 189b801b80000000000745b7c3be4, f647fe67ffffffffffcba4838402 (hex).

Transition birth maxima and exceedances are measured over the entire observed J…firstRepeatedAt−1 trajectory (including its one returning segment), with mature caps [m,m+1,m+1,m+2]. Several third/fourth births do exceed the mature bounds during approach: their observed maxima are respectively m+2,m+3, and these are counted explicitly, not artificially clipped. Both engines use the unbounded least-free rule: first via exact BigInt lowest zero bit, second via increasing offsets from m until the first not blocked, with no upper cutoff. The initial finite masks can contain pending old wider edges. After the deterministic four-tuple return, replay the entire final common period: all first three births are m or m+1, all fourth births ≤m+2. The first row was ≤m and second ≤m+1 throughout the measured trajectory, which contains the complete returning period. All period checks therefore establish precisely the mature lower model, not a false transient width statement. In every final period, the second uses m+1, hence all four groups are Type B. No pure-third origin B value is asserted.

## Independent exact collision evidence

As in the earlier 25-group packet, reconstruct short F from the first three rows; verify its involution, N² positivity, U decrease, fourth-strand invariance and exact strand counts. Both algorithms reconstruct all integer winding/crossing labels and full incidence pairs; they agree on all four return masks and every witness coordinate. Each of the four groups has one active fourth strand and exactly two potential fifth transport strands, both individually impossible by a paired N² collision. The same independent singleton-gap calculation also finds sufficiently long gaps of both interval index parities for each group; this is a short alternative proof of the same collision phenomenon, not an extra result count. The general no-fifth-period criterion then proves eventual exclusion for every actual fifth phase in all four mature lower histories. Sixth is bounded by its usual displacement cap in those tails.

Source SHA256 for two final reruns: 9914ddf8dbf0ba5590a3fdc7dd89a6837f47e63f2f9e4ac9d61c94cd854bbf6b (FifthFourIncidence29.js), 226ac8214c0c6009e429e6257d5a73127c009a62d960b308a6775a977e04fd76 (FifthFourLift29.js). Actual EXIT0 in 19.866s and 20.202s, respectively. Canonical four records (including trajectory maxima, all eight explicit collision-coordinate pairs, exact repeated states, and singleton gap witnesses) SHA256 f7090407caa742ba797d6c058e2fba6f98f0a01c03b9c2c92f44b113150fb719. The four common periods total 6,174,632 columns. The fifth-transport mature scope is now k1…29 conditional on their verified actual lower-band histories, with 98 explicit paired-class witnesses cumulatively. This is not a proof for arbitrary m.

    node FifthFourIncidence29.js 26 27 28 29
    node FifthFourLift29.js 26 27 28 29

The dual runs were performed by the Wider agent; root audit is separate.

Independent main-dot verification: read and matched the exact old k25–28 anchors and performed a separate complete direct-offset, unbounded projected replay from each J to firstRepeatedAt and across the full common P. All four return states, transition maxima/exceedance counts, common periods, and the singleton T step counts (21632/21382/22170/24370) and both long-gap counts matched. The two Wider full collision records were independently compared exactly; root reran the complete transfer and short-gap witness, not a third full incidence algorithm.
