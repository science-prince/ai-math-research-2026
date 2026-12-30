# Explicit compatible five-row projected model with fifth-only overflow

GPT-6.2 Sol(max), dot/Wider, 2026-12-30. This is a family of abstract projected tails, and is not reached from the actual center-two origin. It is not an original A006018/Left to Solve counterexample, not an implication about H1, and not an official stock submission. It refutes a proposed proof step: parity synchronization plus the full post-band greedy transition does not force the fifth new color inside m+2, even for all m divisible by four and four compact earlier rows.

## Construction

Take m≥4 divisible by 4, d=m+1, S=m+2, L=S+1. The external lower-band blocker at each column forbids exactly the nonnegative offsets 0,…,m−1; this is the projected environment delivered by a true lower band, not a claim about the absolute prefix of the example. The integer variable x below is a synthetic tail coordinate, and r=x mod 2S always lies in 0,…,2S−1.

The first row uses x+m for the first m residue classes modulo 2m and x−m for the other m classes. The second uses the complementary sign, and the third uses x+d at even x and x−d at odd x. Their residual short matching F uses x−d at even x and x+d at odd x. The fourth uses x+S when r=0,1; x−S when r=S,S+1; and F(x) elsewhere. The fifth uses:

| residue r | resulting mate |
|---|---|
| 0 | x+L |
| S+1 | x−L |
| 1 | x+d |
| S | x−d |
| 2,…,S−1 | x+S |
| S+2,…,2S−1 | x−S |

All five maps are fixed-point-free involutions. For the fourth, the long pair uses residues {0,1} and {S,S+1}; this four-element exceptional set is invariant under F (F matches 0↔S+1 mod 2S and 1↔S mod 2S), so the short F choice is paired on its complement. The fifth is paired exactly by its table. The first, second and third pair by sign antiperiodicity.

The genuine projected update processes each new row in order. An occupied offset zero means that this row's long-enough prior endpoint reaches the current column and the row closes. Otherwise it takes the first forward offset not used by the row's own pending endpoints or the prior rows opening in this column. For the constructed matchings each designated forward partner is free in its own row by involution (its mate is the present x, not an earlier origin). All minimum tests are as follows:

1. Exactly one of the first two rows opens +m at each column, so it chooses the least unblocked gap. The other closes.
2. The third at even x opens +d, the next gap after blocked +m. The third at odd x closes.
3. For the fourth at residue 0, +d is blocked by the third, so +S wins. At residue 1 the third closes, but the candidate x+d has residue S and its fourth-row mate is x+d−S=x−1; it is already pending. Then +S wins. Outside those residues the fourth opens only on odd x not closing a long edge, using available +d. All other phases close.
4. At residue 0 the fifth sees +m, +d, +S blocked by the earlier openings and takes +L, beyond m+2. At residue 1 it takes +d, unblocked by the third (which closes) and fourth (which opens +S). At residues 2,…,S−1 exactly one of rows three/four opens +d, so the fifth takes +S. All other fifth-row phases close.

The forward choices are consequently disjoint across rows and exactly greedy in every column; the same reasoning holds after any number of periods. At x=0 the five pending counts are 0, m, m/2, m/2, 0. All are even because 4|m. At every subsequent column each row's pending parity flips once (one new future endpoint or one already pending endpoint harvested, never both), so synchronized parity persists. There is no hidden impossible parity state. The first four prescribed maximal gaps are m,m,d,S. The fifth makes +L at exactly residue zero modulo 2S, with density 1/(2S) and least birth period 2S. The full state returns at lcm(2m,2S)=mS, which is also the joint least period since the first and last birth streams have least periods 2m and 2S.

## Checks and limits

FifthFamily.py independently simulates all five rows for their entire joint return using ordinary sets of pending endpoints, proving exact agreement with the explicit matching maps on finite instances m=4,8,12,16,20,24,28,32,40,60,80,100. It verifies inverses, column disjointness, every competing offset, synchronous parity and return. Source SHA256 d945ac58ad466104c0b92c9f88394e17fe60b7995a21544faf6cea1f084d4c67, EXIT0. For m=8 the seed [0,255,170,340,0] returns at 80, with +11 at 0,20,40,60 and no +11 in the first four. The general family is a paper proof by explicit residue cases; the finite run is reproducibility evidence, not its logical basis.

The main target quantifies the actual center-two boundary and every literal mex cell; none of the construction asserts these phase masks occur in it. A proof of genuine fifth confinement must use information beyond synchronized parity and the abstract lower-band update (for example, invariant constraints on the actual third/fourth phases). Similarly, even if the fifth is proved compact for all actual k, the seventh and eighth still require proof.

The closed m=8 native replay is in FifthCycleM8.lean, SHA256 c9633027157a2fcf0d5ad3ace162cd0516fbfe85694cf0bf8f3abe3d241e1536, strict Lean 4.33.1 EXIT0 50.654s. It verifies the first-zero semantics, exact 80-transition return, synchronized parity in every state, all five bounds and the fifth excess every 20 columns within the return. The exported indefinite_fifth_overflow shows +11 at each multiple of 80 by induction. All five audits are propext/Quot.sound only. This remains a projected model, never a true-origin Lean theorem.
