# Width-normalized oblique half room

Translate global chamber coordinates (x,y) to (x,v) with v=y-h.
Its retained half is exactly x-v≤h; its allowed live origins satisfy
x-v<h, so the cap equality is absorbing. After translation the roof is
(i,⌈i/2⌉), the rear staircase is around x+v=-1, and the only source jet at
clock 2m, m≥1, is (2m,m)→(2m+1,m-1). There are no width-dependent terms
in any of these three inputs; only cap membership (and the terminal
clock of interest) depends on h. Opposite diagonals and the turn rule
commute with this translation.

QuietTailV12 proves this exact autonomous recurrence, including the
necessary exclusion of a rim-to-rim seed edge when mathematically
extending the roof formula to all i, and exact equivalence of normalized
half-room quiet to whole-room quiet at every clock n≤2h. Standard-only,
28 audit commands, 30 display lines. Substantial simplification of the
uniform proof search, not a proof of the terminal condition.

One convenient moving frame uses m=floor(n/2) and translates by (2m,m).
In that frame the rail and incoming jet formulas are stationary, the cap
is a countdown h-m, and every live lineage is nonincreasing in relative
horizontal coordinate. Those observations suggest a finite-state late
tail proof, but do not yet rule out old long-lived lineages outside the
near-rail tail. Do not assume such a uniform cutoff based on the finite
trace.
