# V839--V841: all exact radial boxes and all admissible orders of the lowest shell

The exact registered lowest child starts with ordered antipodal radii, unit
minimum radius, seven exterior radii equal to 5.013, phase angles in [0,pi],
and both signed pair separation bounds. Strict local Lean V838 already shows
that any such candidate with r6<3.500 has r6>3.330 and r1<2.358<=r2.
Separate proved prefix facts give r3>=2.586, r4>=2.828 and r5>=3.113;
r0>=1 and r1>=1.414 follow from the original assumptions. No virtual motion
is used for the exterior cross-constraints in the final numerical proof.

The five closed root boxes partition the entire remaining r6 span
[3.330,3.500]. The first 543 terminal boxes closed in a bounded incremental
maximum-weight search; then 24 pending frontier roots subdivided to 104
more closed terminal boxes. No root or leaf is missing: independent
structural replay checks 642 closed cuts, 647 boxes and shared boundaries.

For every pair, bound D(a,b,gamma(k)) <= 4 on all four radial corners
with exact integer arithmetic, where gamma uses a certified degree-six
lower bound on cosine at k*pi/1e6. Separate convexity extends this check
through the whole radial box. A positive k then forces both directed
projective angular gaps to be at least k ticks; k=0 needs no positive
bound. Normalize only by monotone radii and the exact necessary
r0^2+r1^2>=4. The exterior axes are equal-radius labels, so rotate the
outer label immediately preceding the marked r6 axis to the anchor; all
orders are covered by inserting the other six inner axes into that seed.
For each insertion prefix, the required differences form an integer
weighted directed graph. A positive cycle is inconsistent. The
independent checker recomputed the exact polynomial matrices and used
synchronous Bellman--Ford, not the original incremental Floyd recurrence
nor its inherited contradictions. It excluded all 647 boxes after
581251 tested prefixes and 527510 rejected subtrees.

This is a complete independently replayed exact computational/paper
certificate for the lowest child, conditional only on already established
real geometric reductions and angular-order soundness. The full lowest
child has not yet been verified by Lean or accepted/submitted officially.
The separately checked mixed virtual-inner premise is included as
support; in the tested comparison it produced no gain, and the final
closure uses actual radial gate bounds instead.
