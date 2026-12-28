# Exact folded oblique-room model and finite check

The pure Lean statements in QuietTailV9 establish the projected lower
half including the diagonal evolves autonomously, and quiet there is
equivalent to full-room quiet. QuietTailV10 adds uniqueness of any half
history satisfying the same seed and step and therefore proves the same
equivalence for a separate half program. These are exact uniform statements
for widths h and clocks at most 2h, but neither claims full-room quiet at 2h.

The independent executable half recurrence ignores mirror-crossing edges
and suppresses diagonal heads. It preserves the closed half's initial
walls, all edge births and all strictly lower live-oriented pairs. The
transverse mirror-crossing edges, when added, join already occupied
endpoints; their opposite diagonals would lie inside the reflection
diagonal and cannot be proposed. All other opposite diagonals tested in
the closed half remain in it.

FoldedReplayV1.py compares every exact lower-half birth/roster set against
the literal full recurrence, plus multiplicity two for every live roster's
reflection count. It exited 0 for 168 widths: 1–160 plus
191, 197, 255, 256, 257, 383, 511 and 512. The matched transcript spans
30,884 step clocks (plus the initial wall sets); 1,373,937 lower edge
records versus 2,752,576 full edge records (both include walls), and
702,650 cumulative lower live heads. All tested terminal live rosters
were empty. Full half transcript SHA-256:
`935f9e68d2f56064a31d7ed261c8096ae7a64b6a34667bd834ebf03c9182a6c8`.
This finite endpoint fact is not a proof of uniform extinction.

The proof treats symmetry, no axis heads, and an already visited endpoint
when an edge crosses the diagonal as exact structural lemmas, rather than
assuming anything about how far chamber activity may spread.
