# A335898: Exact dyadic fronts (research stage)

This independent draft adds an exact formula for the last index below every
dyadic value in the Booker–Alkan recursion, and exact period-three collars at
both ends of the central band. Read [DYADIC_FRONTS.md](DYADIC_FRONTS.md) for the
induction, prior-art boundaries, and sharp intermediate-value windows.

The existing official dyadic-band theorem already gives the right endpoint and
leading asymptotic growth; neither is claimed as a new result. Our latest
checked scope is a paper theorem with a small seed certificate and matching
independent integer prefix replays. The surjectivity question remains open;
this is not an official submission or a stock Lean acceptance.

Reproduce with `python3 seed_dyadic.py`, `python3 audit_dyadic.py`,
and `node replay_dyadic.js`. Raw stdout, elapsed timings and process exit
statuses are preserved. A full finite replay reaches 32 million terms,
whereas the (k=7) diagnostic only replays the local collar.
