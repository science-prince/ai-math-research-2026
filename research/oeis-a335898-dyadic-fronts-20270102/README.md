# A335898: Exact dyadic fronts (research stage)

This independent draft adds an exact formula for the last index below every
dyadic value in the Booker–Alkan recursion, and exact period-three collars at
both ends of the central band. Read [DYADIC_FRONTS.md](DYADIC_FRONTS.md) for the
induction, prior-art boundaries, and sharp intermediate-value windows.
In particular, every value one below a power of two occurs, with exact
last index given by the front. The official band proof already gives
the powers themselves and the values one above them.

[WIDE_RIGHT_STRIPS.md](WIDE_RIGHT_STRIPS.md) proves a stronger description of a
large right-hand strip: an exact compressed rank recursion and a sharp
decay law with oscillation for the proportion of values one above that power.
Its exact rank agrees with 123,332 independent finite prefix checks;
compressed queries through level 550 are not direct sequence scans.
[WIDE_LEFT_STRIPS.md](WIDE_LEFT_STRIPS.md) establishes the mirrored sparsity
law before the exact left front, with its own lattice normalization and
59,281 independent exact backward-prefix checks. The follow-up
[EXACT_LEFT_RANK.md](EXACT_LEFT_RANK.md) obtains exact random-access ranks
on the almost-full trimmed left strip, with 59,061 direct prefix comparisons.

[TWO_AWAY.md](TWO_AWAY.md) combines the strips using a two-grid nesting
argument to show **every positive value two away from a power of two occurs**,
with explicit occurrence windows. This adds (2^k-2) and (2^k+2);
it does not show all positive values occur.

The existing official dyadic-band theorem already gives the right endpoint and
leading asymptotic growth; neither is claimed as a new result. Our latest
checked scope is a set of paper results with a small seed certificate
and matching independent integer prefix replays. The local Lean 4.33.1
modules now check the four abstract tag identities, the abstract all-order
collar shape, and the full abstract left-front **induction step**
(A335898DyadicFront.left_step, with its explicit old-front/right-bound
premises). This step uses only propext, Classical.choice and Quot.sound.
[LEAN_FRONT_SCOPE.md](LEAN_FRONT_SCOPE.md) separates the finished kernel
lemma from the not-yet-checked exact official-sequence wrapper.
The surjectivity question remains open; this is not an official submission
or a stock Lean acceptance.

Reproduce with `python3 seed_dyadic.py`, `python3 audit_dyadic.py`,
`node replay_dyadic.js`, `python3 replay_wide_strip.py`, and
`node rank_wide_strip.js`. The new left rank has independent
`python3 replay_left_segments.py` and `node rank_wide_left.js` checks.
Raw stdout, elapsed timings and process exit statuses are preserved. A full finite replay reaches 32 million terms,
whereas the (k=7) diagnostic only replays the local collar.

[Exact local Lean proof against the official sequence](local-exact/EXACT_LOCAL.md): both the exact last-low dyadic front and the principal plateau now kernel-check on pinned Booker–Alkan dependencies, with only standard axioms. The source identity and two actual receipts are included. This is not unchanged original stock acceptance, an official leaf proof, or a formalization of the entire two-away occurrence result.
