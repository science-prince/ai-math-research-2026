# A194697 right-band causality and light cone V2

V2 includes unchanged V1 plus seven audited results. Lean 4.33.1 with pinned QuietTailV14 and ConcreteRoomV1, --stdin -DwarningAsError=true --trust=0: EXIT0, 15 standard-only audits. The exact combined source is provided and does not require a separately built V1.

- Fresh heads and every edge not in the static seed obey x ≤ n and x+v ≤ S(n); the proof uses the exact birth orientation, actual phase and jets, not finite observations.
- A retained unit edge in this envelope has both endpoint depths ≤ floor(n/2)+L+2. Therefore cap cannot interfere there while h−floor(n/2)>L+2.
- With n≥K+1 and S(n)≥L+2, every retained static wall segment is exactly part of the infinite staircase ledge, because both endpoints have x≥0 and rear edges have endpoint-sum −1. The ledge is invariant under translation by (2,1), and the edge-window test is invariant under that translation plus two ticks.

These triangular bounds make it possible to turn the experimental 32-step two-tick cycle into a finite certificate for the right band. They do not establish that all dangerous heads stay in the band, that the 32-step state equality persists, or the full original conjecture.
