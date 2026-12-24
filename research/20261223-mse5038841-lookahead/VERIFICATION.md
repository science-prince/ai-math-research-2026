# Reproduction and verification boundary

Run bash replay.sh with the absolute path to Lean 4.33.1.
The manifest covers all retained files except itself. The wrapper
pins release commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, uses a
single thread, trust 0 and fatal warnings, and compares the Lean
and isolated Python output byte-for-byte to the frozen logs.

The Lean kernel checks 27 declarations, with only propext and
Quot.sound used, or no axioms. These include exact forward parity
and residue transitions, affine recurrence conservation,
denominator and two-literal-step bounds, the generated 42-state
table's closure and mass normalization, stationary integer
weights/frequencies and both exact 42-row moment certificates.
No trusted native computation is used. The kernel does not
verify the logarithm estimates, the intersection of arbitrary
full residue cylinders, the quantitative real inequalities or
the terminal counting theorem.

The exact Python replay independently checks 512 state transition
histograms across the 16 policies by literal modulo-200 evaluation,
stationary equations by rational elimination, irreducibility by
both reachability directions, and disjoint rational log intervals
for the optimizer comparison. Powers and log enclosures are
separate tests bounding the six transition multipliers. The
three-macro direct CRT replay checks 640,000 starting residues
(40,000 for each mask), and the selected four-macro version checks
400,000; both compare the joint state, C and J histograms. Five
finite literal dyadic shells totaling 299,584 starts are checked
without transition probabilities. Finite counts are diagnostics,
not substitutes for the paper counting proof. No official
compatible verifier run occurred.
