# Two verified components for the 590³ paper cutoff

Actual standalone Lean 4.33.1, one thread, stdin. No Mathlib, remote
runner, new q range or official submission.

- `Cubic590FivePhase.lean` stock EXIT0, nine standard audits. The
  previous floor-prefix/injected strip code is unchanged logically
  (suppress its old repeated print commands only). The new odd
  five-band decomposition gives (S|\sum \tau r|\le3KRS-5K^2).
  It applies to the actual injective selected-column list in either
  coordinate, in arbitrary order. The separate no-division lemma
  `fixed_shape_capacity` gives strict constant 407/1000 under
  (193RS<1000K). The V1 failed one factor replacement and two
  statement/argument alignments; nothing in it was counted.
- `Cubic590AbsoluteGrid.lean` stock EXIT0, seven standard audits.
  For every natural width (n),
  (2\sum_{j<n}|2j-(n-1)|+(n\bmod2)=n^2).
  The integer coordinate subtraction is signed, including endpoints;
  pairs of symmetric endpoints give the two-step primitive recurrence.
  It also checks the replication to a full rectangle, the two bounds
  (n(n-1)\le2\sum\le n^2), and normalization
  (68n\le70(n-1)) for (n\ge35). Its next Mathlib interface
  must still cast these into the real triangle inequality.
  V1 failed endpoint casts and a library lemma identifier; preserved.

These are independent kernel math components for [the paper cutoff](../20261231-cubic-590-five-phase-column-moments/README.md),
not an actual closed analytic (q<590^3) theorem. The formal analytic
cutoff stays 645³; fully excluded finite Lean coverage stays 576.
