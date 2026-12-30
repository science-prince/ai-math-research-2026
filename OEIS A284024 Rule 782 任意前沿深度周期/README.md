# OEIS A284024 — Rule 782 moving-front periods (research stage)

**Status:** new paper-level structural result, partial only; the registered center guard `oeis-a284024.R2.H3.R2.H2` is still open. No official PR, Mathlib kernel or stock-checker acceptance. Research: dot + GPT-6.2 Sol (max), Wider, 2026-12-30.

## New theorem

On the genuine singleton-origin CA, define F_t(d,y)=c(t,t−d,y) for t≥d≥0. For every fixed D, the moving cap 0≤d≤D has an eventual period dividing 2^D, from time at most 2^D. Exact initialization uses symmetry of the original grid. Each moving bit is updated by a unary Boolean map driven entirely from smaller depths; one cycle's composition is constant, identity or complement. The leading diamond has Pascal parity binom(t,d) mod 2, so the least eventual period of depth d (d≥1) is a multiple of the smallest power of two greater than d. The same bounds hold for the cap.

The existing official moving-border certificate in R1 gives a specific eight-cycle and axis digits in its small depth range; this result proves arbitrary **fixed** depth periodicity but does not determine the general minimal period or the central clock. In particular, fixed x means d=t−x grows with time; the theorem cannot be applied uniformly to prove H2.

## Reproducible evidence

- [FrontDepth.md](FrontDepth.md): exact paper proof and upstream statement/credit.
- [FrontDepth.py](FrontDepth.py), [FrontDepth.js](FrontDepth.js), [FrontDepth.log](FrontDepth.log): two real independent implementations. All 181 depths d=0..180 had identical [d,onset,period,full-stored-stream digest] records (both EXIT0), common SHA256 `9c4fe0526cc4da14e8995c891cec613437028972c293c2578aef976def5ad142`. Maximum onset 478, period 256. Every empirical period attained the Pascal lower bound; **this equality is an observation, not the theorem**. Python additionally compared 129,766 physical sites of a literal full-plane CA through t=90, no mismatch.

Reproduction:
```sh
python FrontDepth.py 180 200000
node -e "$(cat FrontDepth.js)" 180 200000
```

## Exploration, not new solved ranges

Additional [GuardExploration.log](GuardExploration.log) and its `Guard*.py` / `GuardPacked.js` sources preserve genuinely executed finite surveys and a free-boundary obstacle. Actual quadrant-reflected row simulation to t=7000 had no center-guard failure; the independent whole-plane packed BigInt simulation agrees through t=1800, not 7000. The radius-18 private patch initialized at true t=150, with an **artificial** subsequent exterior, gives a scalar-replayed guard failure t186 / clock failure t193 even with the official allowed eight-bit local core codes enforced. This is not the original CA orbit, not a refutation of H2, and not a failed stock proof. These are auxiliary research observations only.

## Attribution and references

- Original OEIS conjecture: Chai Wah Wu, [A284024](https://oeis.org/A284024).
- Official formalization: @clementtrecourt. Existing R1 reflection/support/axis/border work @qu1r0ra, @thehalvo, @NOELOO6; R2.H3.R2 @qtyan0721, with earlier @ipt01titus / @NOELOO6 credits as in source. [Official R1](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284024.R1.lean), [exact remaining leaf's parent](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284024.R2.H3.R2.lean).
- The existing finite base H1 and other merged reductions are not duplicated. Independent derivation of the present scope; no absolute literature-priority assertion.
