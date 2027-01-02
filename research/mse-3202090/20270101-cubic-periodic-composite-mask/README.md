# Periodic proper-factor masks without a per-lane factor array

The modular equation checker needs a sound composite prefilter on the grid (q_j=25+24(J+j)). For a small divisor (d), one residue (r\pmod d) with (25+24r\equiv0\pmod d) certifies the entire periodic bit lane. `factorMask_sound` uses kernel-checked positivity and the guard (d<q_0) to guarantee the divisor is proper at every struck grid value; it never assumes a modulus is prime for soundness. Invalid residue and equality with the candidate value are negative fixtures. Complementing the combined word keeps *every* true prime candidate. The two new propagation lemmas plug this sound mask into the same coarse exponent / residual verification rule, so finite checking no longer needs to store one explicit factor number per q lane.

Released Lean 4.33.1 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, one thread. Generic source: EXIT0 5.890010913 s, seven new standard-only audits. Joined two-window word test: EXIT0 19.346769479 s, two additional named standard-only word audits. Source SHA-256 `6311dbcdf52db8450933ad5a882575c8a388c331bcdeb019a308d65f12a5e033` (63617 bytes), output SHA-256 `8b961b4cc810773698754d175bb3df86165a69e817f4949e319d7b101331bb4e`. These are total Lean process measurements including replay and data elaboration, not per-window marginal runtimes.

| J | Width | Divisor/residue pairs | Marked composite | Unmarked lanes |
|---:|---:|---:|---:|---:|
| 896 | 1,024 | 45 | 739 | 285 |
| 8,500,000 | 32,768 | 1,676 | 27,693 | 5,075 |

At the high window ((204{,}000{,}025\le q\le204{,}786{,}433)), the check proves equality to the exact 32,768-bit fixture. Independent odd trial division across **every** lane in both windows confirms the two complete words, including unmarked prime counts. The high word's 8,194-character hexadecimal literal is *only a benchmark fixture*; the intended scalable checker retains divisor/residue seeds (1,679 suffice for the entire new analytic cutoff), not the literal words for all windows.

This is verifier engineering, not new all-exponent finite coverage. The old monolithic next1024 proof attempt on this first window timed out at 100.244 s with no accepted check (preserved separately), so the accepted all-exponent prefix remains 896 until a positive downstream certificate. No external compute or official checker used.
