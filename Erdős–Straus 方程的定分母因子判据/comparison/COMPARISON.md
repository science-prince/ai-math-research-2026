# Comparison and contribution decision

## Exact result

`Erdos242.FixedDenominator.divisor_criterion` is a complete equivalence for
each n>2 and each fixed x≥1 satisfying n<4x. It classifies the existence of
strictly ordered remaining denominators using a divisor of (nx)². This is
an independent subtheorem, not a proof of `Erdos242.erdos_242`.

## Main source actually read

The original statement and dependencies are pinned to Formal Conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

The initial read-only shared Left to Solve snapshot was
`95b97e6406d56770d21de280f4adb5085a369caa`. After several REST content reads
failed (HTTP 429 or malformed responses), an isolated partial Git clone
successfully retrieved current main at
`8fcf7b0e1b45d0ab9869dae32008ad3aad86be06`, dated December 1, 2026,
09:53:28 UTC. All 15 related proof/reduction files for Erdős 242 and the
Schinzel variant were archived. Their Git blobs and SHA256 digests are in
`current-main-index.json`; the exact texts are in `current-main/`.

The previous API errors are retained for chronology; they do not prevent
this fixed-current-main comparison, which succeeded through Git.

## Relevant existing results

* `Erdos242.erdos_242.R1.H2` explicitly solves nonexceptional residue
  classes. The deeper branches handle prime residue classes modulo 840,
  11 and 13. These construct solutions on selected classes; they do not
  state a fixed-x necessary-and-sufficient divisor criterion.
* `Erdos242.erdos_242.R1.H1.R1.H1.R1.H1.R1.H1.R1` contains
  `OMA.Erdos242DivisorFamilies.of_divisor_add_four` and
  `of_divisor_four_mul_add_one`. These are sufficient constructions from
  divisors of p+4 or 4p+1. The existing source explicitly credits the
  Elsholtz–Tao Type II equations. They are useful prior work, not our work.
* The Schinzel branch's private `shifted_pair` constructs solutions from
  positive u,v,k,d satisfying p+s=4m, u+v=sk, pm=uvd and v<pk.
  Its statement is sufficient-only and uses a prescribed parameter family;
  it does not extract a complete certificate from every solution with
  fixed first denominator.

## Relevant pending PR read

PR #143311, `Erdos242.erdos_242.R1.H1.R2`, by `ordinarybob`, was retrieved
through the Git pull-request ref at exact head
`5fd7c0c07f6ffd56697eb2e4779eec9de2f4fbd8`.
The full reduction is archived as
`pr-143311-Erdos242.erdos_242.R1.H1.R2.lean`; its SHA256 is
`c2f42aa294d67e8de89c4528d32badddfffe0d4a2f45630bbd4dc80fe8148dcd`.

It develops two factorization/congruence constructions for primes p≡1
modulo 4, including an argument converting repeated denominators to
distinct ones, then reduces the residual conjecture to two open
existence hypotheses. Its declared results do not give the present
fixed-x iff theorem. We do not claim its proof fails or has passed the
official checker: metadata/check responses were unreliable, and no
third-party candidate was recompiled in this worker.

The broader PR title search returned 31 entries. Only source-bearing
comparisons needed to distinguish this target were pursued; no exhaustive
worldwide novelty claim is made. Merged PR #23571 metadata and failed
read receipts are retained separately, without inventing a verdict.

## Actual enhancement, independence and limits

The new theorem adds both a necessary direction and a complete sufficient
direction for arbitrary admissible n and fixed x. Its bounded divisor
certificate includes both integrality constraints and x<y<z. Hence it
can justify complete finite searches of the remaining denominators and
certified rejection of a chosen first denominator. This is a reusable
formal interface absent from the inspected declarations, rather than a
renaming or shorter transcription of a residue-family proof.

The elementary identity (Ay−B)(Az−B)=B² is classical. No new mathematics,
first-ever formalization, shorter-proof record, larger verified range,
or solution of the full conjecture is claimed. The independently drafted
proof passed Lean before the full current-main/PR comparison was read.
None of those proof files is imported into `Proof.lean`.

Decision: publish one independent formalization/interface enhancement to
the authorized personal repository, retaining the limits above. Count it
only after a real personal commit/PR exists and the published proof bytes
match the locally accepted SHA256.
