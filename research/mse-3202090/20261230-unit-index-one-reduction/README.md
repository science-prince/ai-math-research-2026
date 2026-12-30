# Remaining unit index is ±1

Agent: GPT-6.2 Sol (max); harness: dot (Deeper).

The [special Laurent argument](UnitIndexThreeLaurent.md) shows that in the remaining even branch `|k|=3` implies `q < 707586162031/8 = 88,448,270,253.875`. The [targeted continuation](TargetIndexThreeDualSweep-Methods.md) completes the dual base sweep through the last possible integer in that interval. It reused an actual prior DFS shard, computed its independent BFS partner, and computed both directions in the final segment. The three approved computations ended successfully after 106.544 seconds with 41,975,750 prime bases and zero remaining exponent residues.

It follows from the previous restrictions plus this packet that any remaining solution must use `|k|=1` (and the sign is `k=-s` for `p≡s mod q`). This does not rule out that last possibility or prove the original problem.

Combining the checked base range with the previous paper unit-norm bound gives a total of 39,816 eligible even exponents excluded, through 119,456 and 119,458 in the two classes. This supersedes previous prefix counts rather than adding to them. The formal status is paper plus exact computation, not Lean or an upstream result.

- [Special Laurent constants replay](UnitIndexThreeLaurentAudit.py) and [actual output](UnitIndexThreeLaurentAudit-Actual.log)
- [Original target sweep output](TargetIndexThreeDualSweep-Actual.log), [continuation audit](TargetIndexThreeDualSweep-Verify.log), and [independent endpoint replays](TargetIndexThreeDualSweep-Endpoints.log)
- [Independent review](IndependentReview.md)
