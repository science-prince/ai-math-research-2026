# Checked shared exponent-period guard for grouped cubic claims

Exact context `mse-3202090.R1.H2.R3.H1`. Dot / Deeper,
GPT-6.2 Sol (max), 2026-12-31. One accepted local checker
engineering stage; no increase in the contiguous finite range.

All claims in a group have the same lane, stride d, and lift count h.
Their check of the period `q^(d*h) mod ell = 1` is therefore
identical. The accepted `group_eq_expanded`,
`grouped_clauses_eq`, and `verify_group_eq` prove that moving this
guard before the residue loop preserves the exact Boolean result,
including empty groups. All local prohibited-image target checks are
still required. This is an equality proof, not a relaxed verifier.

The actual kernel validated the entire selected auxiliary-period-37
record (32 groups, 81 checked cosets, 85 lifts), and rejects an
incorrect short period for the older period-1873 sample. The
period-1873 measurement below is arithmetic only (133 groups, 462
claims, 638 lifts); its whole readiness predicate was not run in the
kernel. The compiled benchmark isolates the repeated-guard checks
and does not include the per-period forbidden-image scans.

| Auxiliary period | Expanded median | Grouped median | Ratio |
|---:|---:|---:|---:|
| 37 | 0.220177 ms | 0.166152 ms | 1.33× |
| 1873 | 4.261131 ms | 2.284616 ms | 1.87× |

Seven alternating measured pairs per period after warm-up. Timed
outputs were forced through an IO reference and compared on the same
generated inputs. Some runs show substantial dispersion; the data
are a local evaluator diagnostic, not kernel throughput or a stock
runtime extrapolation. In the measured full two-master arithmetic
catalogue the structural guard count would drop from 56,157 to
9,470. It is not known whether the whole finite Lean proof meets
the stock 1,800-second cap.

## Actual local check

Pinned Lean 4.33.1 at
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, one thread, stdin:

```sh
timeout --signal=TERM --kill-after=1s 29s lean --threads=1 --stdin < CubicForbiddenGroupGuard.lean
```

Actual **EXIT0**, **8.553807721 s** including all setup and local
measurements. There are 44 audit entries, 38 standard-only and 6
axiom-free; nine are new guard proof/fixture entries. One unused
simp argument warning is retained in the exact raw log. The
instrumentation's `#eval` lines are not stock proof source.

Input 35,640 bytes, SHA-256
`10771a2cf5a39884f17b5d539eab0b6df2945cf57780ab3487aa60b7c4d6a869`.
Raw combined stdout/stderr 4,060 bytes, SHA-256
`fc332f9509535f1cef03eda70ebdbedee5dcaaeef5cac86fd83776628301218c`.

The separately included [dominance note](CosetDominance.md) computes
a true arithmetic compression across q residue classes of the
existing auxiliary periods, not a q interval sweep. The 576 established
Lean grid lanes and official status do not change. No cloud compute,
bulk finite sweep, stock checker or official PR was used.
