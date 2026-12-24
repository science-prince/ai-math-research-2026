# Erdős 1020 H2: finite cover-49 advance

**Result.** At `(r,k,n)=(5,41,224)`, every 5-uniform hypergraph with matching number at most 40 and vertex-cover number at most 49 has at most **2,829,198,008** edges. A full 40-centre star attains the bound. This strengthens the project's earlier cover-48 benchmark; it does not establish the unconstrained benchmark or the exact registered H2.

**How.** Keep the three vertices outside the 43 ordered four-packets as a spare packet. Hall criteria, cross-intersection and a complementary-split calculation charge missing edges. The only ten arithmetically deficient board profiles trigger a local splice. Switching two pairs of packets gives at least 2,159,616 ways out of each bad permutation and at most 24 ways in at each strict-paying board, more than enough to pay the deficit.

**Checks.** The Python replay checks exact rational inequalities independently of the Lean line of calculation. Lean checks the whole finite certificate and the Hall, arithmetic and switching-payment auxiliaries. The combinatorial shifting, graph matching, uniform shadow counting and switching proofs are a mathematical writeup, not encoded as a stock OMA theorem.

**Files.** `PROOF.md`, `EXACT-TARGET.txt`, `Table.json`, `verify.py`, `Cover49.lean`, `kernel_replay.py`, `REPLAY.md`, and plain audit logs. No GitHub changes or official submissions were made by the research worker.
