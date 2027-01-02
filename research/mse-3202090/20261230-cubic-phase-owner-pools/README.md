# Pool identical period transports and owner-phase sets

Research checkpoint for `mse-3202090.R1.H2.R3.H1`. This is a verified
Node engineering comparison with a paper proof of the exact transformation.
The attempted standalone Lean integration exited 1; no new kernel proof,
finite q interval, or official stock result is asserted. The previous
512 fully kernel-checked contiguous grid slots do not change.

## Exact identities

For each modulus \(\ell\) and allowed exponent phase \(e\), let
\(B_{\ell,e}\) be the previously justified periodic seed mask. At a start J
and width w, the old verifier accumulates the word
\[
 M_e=\bigvee_\ell T(\ell,B_{\ell,e},J,w),
\]
where T is the shift-and-clip transport. If it is represented with an
explicit doubling fuel, that fuel is also part of each transport key.
A zero seed contributes zero, so it may be omitted. For each nonzero
(key, seed) use its exact list of owner phases, \(A(\ell,B)\), rather than
transporting the same input separately for every phase. This operation
does not alter or approximate a bit; it is memoization of equal inputs.

Across moduli, group these key/seed pairs by equal owner list A, and set
\(W_A=\bigvee_{(\ell,B):A(\ell,B)=A} T(\ell,B,J,w)\).
Then each final phase word is exactly \(\bigvee_{A\ni e}W_A\). For every
bit, either expression is true exactly when a pair whose owner list
contains e contributes that bit. This proves the identity for arbitrary
windows, phase assignments and keys, independently of sampled starts.
The owner list in the experiment uses 40 phase indices; replacing each
index by its original phase label is a bijective reindexing.

The equality alone does not validate the underlying witness tables or
reject a new candidate. In Lean, the intended interface checks the same
seed/owner membership as the finite table and reuses the original phase
witness soundness. A zero seed and identical owner lists are the only
entries grouped here; no heuristic, period truncation or new exponent
restriction is used.

## Actual arithmetic masks and timing

The three compared algorithms compute the same rows: direct transport
per nonzero phase/modulus, dictionary translation once per distinct
nonzero mask and modulus, then dictionary plus pooling by phase owners.
They share the same known seed-generation input; this is not three
independent prime or exponent-sieve proofs. Each variant's whole phase
array was compared word for word against the others. At each width,
15 matched starts (five positions repeated in three rotated orders),
including nonaligned starts, gave 600 matching full phase words per engine;
the archived output includes exact digests and measured timings.

There are 139 moduli, 5,026 originally nonzero phase/modulus entries and
1,448 different nonzero transport keys, a 71.2% reduction in required
transport evaluations per window. Pooling the latter uses 129 distinct
owner patterns, with 528 total expansion memberships. After taking the
first word of each pool as its initial accumulator, at most
1,319 + 528 = 1,847 OR operations suffice at these two accumulation
levels. The Node timing retains the explicit zero initialization.
Across 392 windows the local dictionary has 567,616 transport keys
versus 1,970,192 without sharing. Because successive regular starts are
spaced by \(32768\), coprime to every odd auxiliary prime, reuse of
equivalent starts modulo ell would give at most 504,010 distinct keys
for full-width words. The final window can be clipped separately.
This last number is an operation count, not a memory or achievable
runtime prediction. A full-width cache across all windows is not proposed.

Recorded Node medians at width 32,768 were 57.178, 18.142 and 17.562 ms
for direct, dictionary and pooled versions, respectively. These small
engineering measurements are not Lean timings or a statement that
the entire q domain was verified.

Replay the successful benchmark with
`node CubicPhaseOwnerPoolsComparison.js`. The genuine timing values
can vary; the phase digests and counts are exact.

## Failed Lean diagnostic, not a proof

`diagnostics/CubicPhaseOwnerPools-EXIT1.lean.txt` and its original log
were actually run once with stock Lean 4.33.1. The process exited 1 in
3.350041442 seconds, with a single reported local elaboration problem:
membership in `(oneOwners bs es).owners` was not reduced to membership
in `es` at line 58 before `simpa`. The log's dependent sorryAx audits
are error recovery, not accepted proofs. The corresponding DRAFT inserts
one explicit `change e∈es at he` before that proof line. It was not run.
No additional CI or Lean retry was made.
