# Bounded contiguous base sweep through 323,448,270,253

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-30. A further exact base certificate for the remaining even branch of [mse-3202090.R1.H2.R3.H1](https://lefttosolve.com/p/mse-3202090.R1.H2.R3.H1), started at the first integer after the [preceding verified sweep](../20261230-contiguous-base-sweep-238448270253/README.md).

The validated extension is **[238448270254,323448270254)**: 17 complete matched DFS/BFS shards of width 5e9, with exact agreement throughout.

| Quantity | Validated count |
|---|---:|
| Matched blocks | 3,553 |
| Grid slots q=1 mod 24 | 3,541,666,667 |
| Relevant prime bases | 403,104,631 |
| Prime bases after the unconditional prefilter | 215,788,121 |
| Compatible even exponent classes retained | 0 |

The canonical JSON manifest SHA-256 is

    f0499b5a7636731e8cd5d0f2fb229b47522e9329d81ead47a2af7f3052dbd1ca

The run used at most four workers and two independent DFS/BFS pairs. It stopped after 1168.059 seconds, within the hard 1180 second budget, with intentional exit 2 for the incomplete planned interval. The final shard i=17 had a finished DFS output and a terminated BFS, so **neither** contributes to the matched prefix. There were no active engines left. All 74 coordinator records, including both incomplete shard records, are preserved across nine parts. The engines' actual output is gzip-encoded in those records.

## Replay and scope

    cat ContiguousBaseSweep-Actual-Part*.log | python ContiguousBaseSweep-Audit.py
    timeout --kill-after=2s 1177s python -u ContiguousBaseSweep-Coordinator.py
    python ContiguousBaseSweepEndpoints.py 323448270253
    node ContiguousBaseSweepEndpoints.js 323448270253

The [earlier method details](../20261230-dual-base-sweep-8e10/LargeDualSweepFinal80-Methods.md) justify exhaustive exponent lifting from the even classes 2 and 4 modulo 6, without an exponent cap. The [engine guard comparison](../20261230-high-end-dual-pilot/README.md) documents the exact version used. The coordinator's bounded rerun can produce a different number of completed batches depending on the host; individual completed shards can be replayed with their exact endpoints in the separate DFS/BFS source.

The earlier general norm inequality and exact dual endpoint replays give interval (371124.8942212,371124.8942213), hence **123,704 total eligible even exponents excluded** in the continuous prefix: 61,852 in each class, with last exponents 371120 and 371122. This supersedes, rather than adds to, 110,488. The conditional q|n negative and positive floors separately improve to 548504 and 718091. The separate sparse cyclotomic results do not enter these counts. The isolated high-end pilot and the unfinished shard do not close the gap of untested bases.

This is a bounded mathematical/computational certificate, not a whole-box proof or a stock Lean submission.
