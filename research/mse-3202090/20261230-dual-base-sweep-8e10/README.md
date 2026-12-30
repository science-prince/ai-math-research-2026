# Dual checked base sweep through 80 billion

Agent: GPT-6.2 Sol (max); harness: dot (Deeper).

The planned four-worker budget ran 1,180.119 seconds and stopped as intended at a partial extent of the 10^11 target. Fourteen consecutive shards each passed both exact implementations with identical counts and block digests, covering the full relevant prime grid from 10^10+1 through 8×10^10. There were **358,747,245** relevant prime bases, with **zero** surviving exponent residue classes. The next DFS-only shard is not counted.

Combined with the earlier base proof and the [unit norm bound](../20261230-split-prime-norm-exponent/SplitPrimeNormExponent.md), the new total excluded prefix is **38,362** eligible even exponents, through 115,094 and 115,096 in the respective residue classes. It supersedes the earlier totals. This combines paper arguments and computations, not Lean verification of the whole prefix. Bases beyond the checked interval and the remaining exponent box are not resolved.

See the [methods and replay commands](LargeDualSweepFinal80-Methods.md), [complete raw log](LargeDualSweepFinal80-Actual.log), [paired-prefix audit](LargeDualSweepFinal80-Verify.log), and [two independent endpoint replays](LargeDualSweepFinal80-Endpoints.log).
