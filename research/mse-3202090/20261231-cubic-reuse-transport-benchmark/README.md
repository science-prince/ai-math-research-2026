# Local periodic seed reuse: two matched widths

Exact research context: `mse-3202090.R1.H2.R3.H1`. Dot / Deeper,
GPT-6.2 Sol (max), 2026-12-31. This is one measured checker engineering
stage and not a new q interval, stock check, or official result.

The two probes lie within the already independently checked
first-billion range. The benchmark forms the same masks for eight
coarse exponent phases (2, 16, 34, 58, 82, 100, 106 and 118 mod 120).
The arithmetic inputs contain 139 auxiliary moduli and 31 selected
small factor rows. There are 1,015 phase references to 626 distinct
nonzero `(period, seed)` keys. The direct implementation tiles and
clips each phase reference. The reused implementation constructs the
wide master period words once, clips each unique key once per
window, and ORs the same references. The bits match for every
phase on both inputs. The mask algorithm and independent literal
lane walk share candidate seed data, not their transport algorithm.

Two representative survivor words, one per width, independently
match literal per-lane lookup under actual `decide +kernel`.
They are numeric equalities, not readiness of all witness rows and
not full cubic exclusions. The remaining arithmetic equality and
timings use the local compiled Lean evaluator, not kernel timing.

| Width | First q | Last q | Direct median | Reuse median | Speedup | Residual offsets median |
|---:|---:|---:|---:|---:|---:|---:|
| 1,024 | 307,522,321 | 307,546,873 | 10.643 ms | 4.727 ms | 2.25× | 0.253 ms |
| 32,768 | 307,624,777 | 308,411,185 | 32.759 ms | 8.140 ms | 4.02× | 12.515 ms |

Elapsed medians of nine alternating-order timed pairs per width
after warm-up. Master preparation, 61.663 ms (once), amortizes
after about 3 wide windows in this specific sample. The separate
composite mask timings were 0.546 ms and 1.300 ms. Width 32,768 had
614 residual phase/lane pairs after the selected masks. The residual
times above measure only enumerating mask offsets, not validating
their remaining modular witnesses. This makes offsets, rather than
transport, the largest measured post-preparation stage in the wide
reused probe. The true finite proof would still need its witness
readiness and residual checks, all phases, and actual kernel timing.

## Timing validation and exact replays

The first run actually passed its word comparisons and the two kernel
equalities, but pure computations occurred outside the timestamp
brackets (impossible submicrosecond spans). Its timings are **invalid**;
the log is retained to make that failure auditable. The corrected
run uses a clock-dependent-but-value-preserving input and materializes
the whole result through an `IO.Ref.set` before the end timestamp.
Full mask and independent count comparisons remain enabled. The
instrumentation is a diagnostic only; `#eval` and IO are not part of
the intended stock proof.

Pinned released Lean 4.33.1,
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`:

```sh
set -o pipefail
python3 -B assemble.py instrumented | timeout --signal=TERM --kill-after=2s 52s lean --threads=1 --stdin
node generate.js | node compact-seed-check.js
```

Both actually exited 0. Original wall 21.355475578 s; corrected wall
19.680833937 s. These are whole Lean process wall times, not the
arithmetic stage times. The corrected log has ten standard-only
axiom audits, eight from copied dependencies and two exact
numeric references. `assemble.py` reconstructs the exact 261,288 B
and 261,966 B sources from the archived generator and templates,
checking SHA-256 before emitting; the raw logs and hashes are saved
separately. No persistent workspace writes or cloud compute were used.

## Format assessment (not a Lean speed claim)

Decoding all 626 seed words as set-bit positions and as nonzero
16-bit chunks independently preserved the exact values. Selecting
hex or set-bit positions per seed reduces seed-literal syntax from
228,369 to 44,355 characters (80.58% reduction; 94 hex and 532 sparse
choices). That excludes metadata, imports, and certificate readiness
proofs. This comparison is arithmetic/static, not an actual Lean
build of the compressed encoding. Keeping only these short seed
representations is compatible in intent with the 1,850 KiB stock
cap; it does not establish source fit for the full table.

A **754-window** verifier needs less than **2.387 s of actual kernel
time per width-32,768 window on average**, even before other work
counts against 1,800 s. These observed evaluator timings do not
establish that. The next target is a packed seed table with exactly
verified period words and a direct Boolean traversal of live lanes
(to avoid building lists when only a checked predicate is needed),
then separated real kernel timing. The 576 contiguous kernel-checked
grid lanes and the exact official status stay unchanged.
