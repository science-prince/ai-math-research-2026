# Scaling assessment, not a benchmark

The analytic Lean cutoff requires 24,695,999 grid lanes. After the 576
already covered, 24,695,423 remain. At width 32,768 this is 754 windows,
including the final clipped window. The official step checker examined
on 2026-12-31 caps the file at 1,850 KiB (1,894,400 bytes) by default and
allows at most 1,800 seconds for Lean. The absolute average window
allowance is therefore 2.387 s, or 1.989 s with 300 s reserved for the
non-window work. These are budget divisions, not achieved rates.

One dense mask of all 24,695,999 q lanes would require 3,087,000 raw
bytes even before converting it to a Lean literal. Storing one 32,768-bit
composite mask per window is comparably large, and storing all phase
words is far larger. Do not archive dense full-domain or per-window
phase literals in the prospective submission. The existing analytic
aggregate alone uses 399,231 source bytes, before its adapter modules.

The reviewed next architecture is:

1. Store exact small period seeds with checked coset validity. Reuse the
   existing owner-phase mask equality to share equal seeds and transports.
   Literal compressed seed packets can be validated once; no trusted
   claim of an externally calculated cubic image or period is needed.
2. Form a composite mask once per window from verified factor seeds;
   generate fine masks as needed and combine with the checked AND
   adapter. For a sparse coarse survivor list, an equivalent positive
   test may find one checked witness directly from a periodic seed in
   each fine phase, without materializing the full fine masks. The direct
   sparse optimization itself has not yet been implemented or checked.
3. Try g=3 first and add a few other checked refinements only if needed.
   Every genuine solution survives the union of any sound refinement
   families, so the order and the set of families can be chosen for
   performance. Keep explicit independently checked residual packets
   for lanes that no tested family eliminates. Neither residual count
   nor larger table readiness is established by the next64 sample.

The 18.72 s process rechecks setup and a duplicate 64-lane theorem.
It does not predict the marginal time per width-32,768 window. The next
useful experiment is an independently scoped comparison that puts one
prevalidated table against two widths on an already independently
covered range, and separates table validation, mask arithmetic, and
residual checks; first profile a limited number of phases, not the
whole 754-window box. No such experiment ran for this archive.
