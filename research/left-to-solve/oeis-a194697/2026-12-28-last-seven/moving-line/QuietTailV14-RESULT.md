# Exact two-band reduction of the oblique chamber's remaining quietness

Write v=y-h, d=x-v and n for the integer clock. The retained side is
d<h. The moving-line invariant 2d≥n for every fresh lower-half head
would rule out all such heads at n=2h (indeed n=2h-1) by integer
arithmetic. Exact reflection then rules out fresh heads on the other
side too.

The phase lemma has no velocity premise: odd-clock fresh heads have
a diagonal incoming edge; even-clock heads have an axial incoming edge.
Both have d≡floor(n/2) mod 2. The jet already satisfies the speed bound.
An odd-clock source satisfying velocity is at least two ahead of floor(n/2)
by parity, and a next axial turn decreases d by at most one, so that
transition is safe. An even-clock source that could produce a head
behind the line after a diagonal turn must lie on exactly one of
d=n/2 or d=n/2+2. It suffices that each such dangerous turn is blocked
by an already visited destination or an already present opposite edge.
QuietTailV14 proves those reductions in Lean; it does not prove that
the two bands always satisfy the guards.

MovingLineReplayV1.py checks 170 widths (1–160 plus 191, 197, 255, 256,
257, 383, 511, 512, 769, 1024), 1,210,099 strictly lower fresh heads,
and verifies parity and 2d≥n. Across all 14,209 observed dangerous raw
turns, the exact graph either already had the destination or already
had the opposite diagonal. No simultaneous new conflict was needed.
Observed x−n offsets of source heads that generated such turns:
−5, −10, −22. In the separate diagnostic of the 168-width subset ending
at 512, all opposite blockers were born exactly 5 or 9 clocks earlier.
These finite data do not imply a uniform finite-stencil invariant.

The deterministic finite checker is MovingLineReplayV1.py, 7701 bytes
SHA-256 7fe92a45387dfe4880bcd7af8542afe296e1fca91ba66723041865b9f50b72af.
Verified proof uses exact Lean 4.33.1, `--trust=0 -DwarningAsError=true`,
EXIT0 in 8.412s, 32 axiom audits standard-only (34 display lines).
