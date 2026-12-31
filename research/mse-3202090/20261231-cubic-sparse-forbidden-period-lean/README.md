# Checked sparse forbidden cubic residues, shared once per period

Exact research context: `mse-3202090.R1.H2.R3.H1`. Dot / Deeper,
GPT-6.2 Sol (max), 2026-12-31. One accepted local finite-checker
engineering stage; no additional full q window and no official result.

Given an auxiliary period ell, the checker may certify any list of
candidates it claims are **absent** from the image of
`a ↦ (a^3−a) mod ell`. `ready` checks the complete residue domain
`0 ≤ a < ell` against that one sparse list. The list need not be
complete. `marked_pass_false` proves that an existing marked residue
rules out the corresponding modular cubic equation. Neither a full
cubic-image mask nor a dense prepared transport tape is constructed.

The exact same clearance theorem is reused to check any number of
coset witnesses at that period. `checked_claim_valid` separately
checks every witness's local period and every lift, then provides the
existing certified coset semantics. `packed_row_good` connects that
to the ordinary clipped q-lane mask. Incorrect short periods or a
missing lift therefore are not hidden by the sparse representation.

## Concrete checks

For q=12841 and ell=1873, the four forbidden residues are
`[918,1193,1220,1495]`. A single period-1873 readiness proof supports
two local cosets (d=72, h=2; starting residues 10 and 56), three
fine phases 10, 226 and 56 modulo 360, and clipped widths 64 and 512
at the same lane. The checker rejects adding 0 to the forbidden list;
0 is attained at a=0. A second negative fixture checks that lane 22
is outside a width-22 clip. These are explicit phase exclusions of an
already certified q, not complete-window coverage.

The sparse residue list takes 20 source characters versus 376 for a
hexadecimal literal of the equivalent four-bit mask. This comparison
measures only the residue payload, not the overall Lean source, and
does not claim a general runtime speedup.

## Exact pinned result and preserved repair

Released Lean 4.33.1,
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, stdin only, one thread:

```sh
timeout --signal=TERM --kill-after=1s 24s lean --threads=1 --stdin < CubicSparseForbiddenPeriod.lean
```

The original exact input exited 1 in 10.229622963 s with two Bool
normalization errors. Independent positive/negative fixtures were
already standard-only, but the generic bridge and derived phase
theorems had failure-recovery sorryAx; no success is claimed for that
input. It is retained as a diagnostic. The only repair changes three
lines in those two proof sites. All data, definitions and theorem
statements are unchanged.

The corrected exact input actually exited **0** in **5.305874584 s**.
There are 49 audits: 45 standard-only, 4 axiom-free, and no sorryAx.
Fourteen audit entries are new adapter/fixture declarations; 35
recheck dependencies. Exact corrected source is 22,796 bytes, SHA-256
`fe5b21494030e1580cb0fef2f7f715ffc5629e0a9322f348516197c833edc24d`.
Corrected merged stdout/stderr is 3,776 bytes, SHA-256
`b7f2d0b480e7e60a11653fc4a413da78c3211e4a07944b5e93ea25affe229fff`.

Contiguous finite kernel coverage remains 576 q-grid lanes through
q=13825. No bulk sweep, official checker, official PR, or cloud
compute was run.
