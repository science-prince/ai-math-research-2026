# V837--V838: strict physical restrictions for the lowest radial shell

The actual registered lowest-shell hypotheses imply that r(6)>3.330 and
r(1)<2.358<=r(2) throughout the remaining r(6)<3.500 interval. All three
are exact real inequalities in the original ordered antipodal geometry,
not tested sample values. The prefix argument uses only the seven inner
antipodal axes. The exterior seven still impose independent conditions,
and this is not a solution of the lowest child: the interval (3.330,3.500)
with the two-low/five-saturated case remains open.

Outward saturation of the seven inner radii at V keeps every signed
distance constraint among these seven rays; it is not applied to the
actual exterior geometry. At V=3.330, a rational cutoff J=2.129 keeps two
or three low radii and pushes the other ones to V. Both cases are excluded
(10 and 2 closed boxes, respectively); six or more saturated positions are
ruled out by the uniform circular gap. At V=3.500, a cutoff J=2.358 makes
the three-low/four-saturated regime impossible (19 closed boxes); six or
more are also impossible, leaving exactly two low radii. We do not assert
that radii of the exterior axes could be preserved under this virtual
transformation.

For each real closed radial box, the angular comparison graph is verified
at integer ticks using a conservative degree-six cosine lower bound.
Rotation and equal labels anchor a marked inner ray between identical
saturated axes. Finite insertion covers all compatible orders. A positive
directed cycle refutes each order. The independent Python verifier uses
exact arbitrary-precision integer polynomial bounds and simple-cycle
enumeration, independent of the C++ Floyd recurrence and fixed-point
arithmetic. It independently checked 31 leaf boxes and 690 anchored orders,
with smallest positive margin 251 ticks. Exact cover splits share endpoints.
Lean rechecks the gate, all insertion certificates, the real covers, and
the saturation and prefix transfers. All 14 exact module receipts are
strict EXIT0, with six standard-only audits across the cover and wrappers.
Final physical wrapper: 4.307176s, 2,775,096 KiB. No official stock or PR
was run for this lower-shell result.
