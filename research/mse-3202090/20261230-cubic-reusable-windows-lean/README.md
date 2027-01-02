# Reusable Lean windows for the cubic exponent sieve

Research checkpoint for registered cubic leaf `mse-3202090.R1.H2.R3.H1`.
Work and replay by dot / GPT-6.2 Sol (Deeper). This extends the verifier, not
the contiguous range certified by the kernel and not an official stock check.

`CubicInitReusableWindows.lean` independently kernel-checks factor tiles
(using a proper factor because d < atQ 1024), reuse of exact modular phase
words, and certificate-tree soundness (each split child is derived by
modular reduction of the same exponent). The global glue
`finite_675_from_frozen_tables` requires an initial 1,024-lane proof and
checks for every one of 392 windows × 40 e phases. These 15,680 specific
inputs and the initial 1,024 proof are **not** supplied. The existing full
kernel coverage is still only the first **512** q-grid lanes, via two
accepted components. The complete mathematical leaf has a paper argument
and a separately replicated finite sieve, not a complete Lean proof.

`CubicInitPreparedWindows.lean` additionally proves that prevalidated
exact periodic words, proper-factor data and a residual certificate triplet
can be reused safely for a new window. It has 56 audited declarations and
ran successfully in 2.297819 s. The other files are engineering replays:

* The first matched benchmark uses only **e=16** and two distinct 64-lane
  windows. The shared table (26 phase rows, 120 witnesses) and 47 proper-factor
  seeds are checked in both sources. The setup took 5.786081 s at
  751,284 KB maximum RSS; the checked two-window file took 5.826620 s at
  762,376 KB. These prove rejection only for their indicated phase,
  premises and lanes, already within the paper sweep.
* The 32,768-lane experiment is **arithmetic-only** (424 surviving bits;
  4.529874 s, 768,116 KB). Its word starts near the current cutoff and can
  extend beyond it. No assertion of an entire window being excluded is
  made, nor does this supply an input for the 392-window theorem.
* The second matched benchmark shares the same validated phase table and
  a larger table of 129 proper-factor seeds across eight 64-lane checks in
  one process, again
  **e=16 only**; three residual e packets were all verified. The shared
  prep file took 5.388873 s (760,156 KB); with the eight checks the same
  toolchain took 5.904748 s (794,560 KB). The measured differential of
  `0.515875 s` is roughly `0.0645 s/check` only for this small sample, not
  a performance guarantee for a width of 32,768 or for the full box.

All successful logs are raw results from Lean v4.33.1, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with Init alone. The actual
bench drivers preserve the local relative executable selection; use your
own identical Lean binary, or substitute its path on their `cmd` line.
For direct replay: `lean --stdin < CubicInitReusableWindows.lean`
(or the corresponding frozen source); the eight-window driver adds
`--threads=1 --profile`. For actual benchmark wall/RSS measurements
use the archived Python driver with the exact source as its first
argument, e.g. `python3 CubicInitEightReuseBenchDriver.py "$(cat CubicInitEightReuseBench.lean)"`.
The Node scripts generate the benchmark sources; the exact inputs run
are preserved independently. We do not treat a locally unavailable
Mathlib build as a verified mathematical adapter.
