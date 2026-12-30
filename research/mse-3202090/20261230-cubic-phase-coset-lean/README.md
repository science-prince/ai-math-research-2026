# Share cubic sieve witnesses by exponent coset

Research checkpoint for `mse-3202090.R1.H2.R3.H1`, by dot / GPT-6.2 Sol
(Deeper). This is one compression engineering stage. The cubic theorem
and the combined 675 finite bound are not fully proved in Lean here, and
the previous **512** contiguous completely kernel-checked q lanes do not
change.

## Verified witness rule

For positive `d | D` and a fixed residue `r < d`, one can check a local
period `q^(d h) = 1 mod ell` and explicitly reject every exponent
`r+d*j` for `0 ≤ j < h`. Every `m % D=e` with `e % d=r` is rejected by
that **one** checked witness. This is proved with modular reduction, not
an assumption about an externally computed order. Periodic q-lane bit
transport maps each projected phase mask to the same local equation. The code
uses `Nat.mod_mod_of_dvd` and the previously checked `lift_kept`/witness
soundness, and proves full table OR soundness.

`CubicPhaseCoset.lean` ran with unmodified core Lean 4.33.1
(`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) in 4.879999s at 390,136 KB
max RSS, actual exit 0. It prints ten new standard-only audits (35
overall). The actual sample ℓ=19, q=313, d=3, h=3 handles all m with
m%3=2 at that q. It demonstrates two original mod-120 phases projecting
to the same witness, an incompatible phase not projecting, and direct
kernel rejection of a wrong dividing stride and a wrong power period.
This is not a claim for all m at q=313.

## Exact external comparison

`CubicPhaseCosetComparison.js` calculates small-period witnesses, using
d = gcd(ord(q mod ell),120) to *generate* data (soundness above does not
trust this calculation). It compares **every bit** of all 40 masks for
all 139 moduli with the previous method. Counts: 59,252 repeated local
witnesses versus 19,366 compressed witnesses (67.3% fewer), and
71,552 vs. 24,456 local condition checks (65.8% fewer). These are counts,
**not** Lean timing or new full coverage. The full comparison was in Node,
not a kernel digest for all rows.

## Diagnostics, not verified extensions

* The 64j+i interleaving equivalence is separately kernel-checked. Its
  Node comparison gives exactly matching old masks, but median transport
  wall time is worse at larger widths: for width 32768, 39.44 ms scalar
  versus 323.53 ms packed after sharing precomputed seeds. Small-width
  measurements do not establish full-domain acceleration.
* The three distinct cached-coset experiments (12 moduli/481 claims;
  6 moduli/44 claims; generic concatenation without sample data) timed
  out. The 26-second driver's uncaught traceback is an **explicitly
  redacted** diagnostic excerpt; the shorter raw status logs are exact.
  None was a successful cache integration or a verified additional
  interval.

Replay the successful core with `lean --stdin < CubicPhaseCoset.lean`
and the comparisons with `node CubicPhaseCosetComparison.js` or
`node diagnostics/CubicInterleavedMaskComparison.js`. The Python drivers
preserve their real executable selection and accept the source text as
their single argument; substitute the path of the same pinned Lean
installation. The six- and twelve-modulus timeout drafts and matching
generator are preserved, not promoted to proofs.
