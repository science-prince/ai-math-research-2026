# Batched sparse periods projected to more than one master modulus

Exact context `mse-3202090.R1.H2.R3.H1`. Dot / Deeper, GPT-6.2 Sol
(max), 2026-12-31. One accepted verifier engineering stage and one
arithmetic catalogue measurement. **No complete new q window** and
no official submission.

`CheckedPeriod` stores one clearance proof for an auxiliary
period, plus checked local cosets grouped by q lane, stride d and
period lift count. A claim can be validated at its *own* master
modulus d. If d divides a later master modulus D, the same claim
is valid at D. `projected_table_ready` proves this for an arbitrary
list of checked periods; the ready proof is not recomputed for
each master modulus. The concrete source still checks the power
period once per expanded claim. Moving that repeated condition to a
group guard is a possible later optimization, not an accepted part
of this result.

The genuine sample uses one checked row each for auxiliary moduli
19, 37, and 1873, at q=12841. The same three proof objects yield
complete exclusion of the single coarse exponent phase
`m % 120 = 106`, by two different refinements:

- width 64, master 360 (three compatible fine phases);
- width 512, master 720 (six compatible fine phases).

The width is only the bitboard clip. The theorem mentions q=12841,
not all q lanes in either width. The negative fixture projects to
master 120 and correctly finds no unsupported coarse mask at that
lane. This verifies grouping and cross-master reuse, not additional
finite-range coverage.

## Exact run

Released Lean 4.33.1,
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, stdin only, one thread:

```sh
timeout --signal=TERM --kill-after=1s 24s lean --threads=1 --stdin < CubicForbiddenBatch.lean
```

Actual **EXIT0** in **7.090772170 s**. There are 46 audited theorems,
44 standard-only and 2 axiom-free; 11 audits are new batch proofs
and fixtures. Exact input is 26,834 bytes, SHA-256
`6bfb8886720672680e4365bd7912e9f878f47b921ab16b8c9138964be8877394`.
Raw merged stdout/stderr is 3,512 bytes, SHA-256
`9a4318aff88c8e6a00e38c465c666bc99127cc6c4048fbf344acdd8db8bf1b6a`.

## Compactness and remaining scale

The included arithmetic catalogue iterates only the residue
classes of the 139 existing auxiliary periods (196,139 lanes in
total). It does **not** iterate a q interval or establish a Lean
readiness verdict for these periods. The same coarse construction
at D=120 exactly reproduces the archived 19,366 claims and 24,456
lift checks. The fine D=360 construction has 55,024 claims. Using
local d as identity removes 18,233 duplicated claims from their
union; 56,157 claims remain, in 9,470 lane/stride/lift groups and
131 nonempty auxiliary records.

| Data record spelling | Measured catalogue bytes |
|---|---:|
| Unpacked claims and sparse lists | 1,151,837 |
| Grouped claims and sparse lists | 427,707 |
| Hypothetical grouped list/hex hybrid | 321,798 |

Each estimate sums the exact UTF-8 text of compact records, before
top-level syntax, verification dependencies, or final theorem
source. Grouping and expansion were checked arithmetically;
the hypothetical hybrid selector and the full data catalogue were
not compiled. Sparse-list membership across all proposed marks
has a worst-case 48,267,995 equality comparisons; a verified
bit-membership representation could avoid this for dense periods.
The actual kernel setup time in the 7.09-second sample is for only
three period records, not a comparison to dense setup or a
full-box estimate.

Run `node measure-period-catalogue.js` for raw summary plus every
period's numbers. The compact summary and CSV are archived. The
contiguous Lean finite range is still 576 grid lanes through q=13825.
No cloud compute, broad sweep, or official checker was started.
