# Rooted tree leaves at order ten and one-vertex extensions

**Research stage 27 (N87).** The conclusions here are integral and constructive, but cover specific classes, not the unrestricted Yuster conjecture. Let B(n)=max(0,ceil(n(n−3)/6)). The ordinary value at n=10 is known from [the prior certified census](https://github.com/05oz/certify/blob/main/tt3-paper/note.md); the new check adds a specific spanning-tree shape and permits any chosen root.

## 1. Every order-ten tournament has this rooted leave

Given any tournament T of order ten and any designated vertex x, there is a packing of **twelve** transitive triples leaving a single spanning tree: the root x has three neighbours and each has two leaf neighbours. In addition, the three packing triples using x can be chosen so that the nine others leave a Hamiltonian 9-cycle on T−x.

Here is the finite certificate method. Compute a packing of nine triples on T−x with a Hamiltonian leave C, as in [stage 26](MATCHING_AND_NINE.md). Index the nine cycle edges cyclically. For each residue r mod 3, the edges r,r+3,r+6 form a matching on six old vertices. If all three are good, meaning that together with x each is transitive, append those three triples. Removing the three old cycle edges leaves three 3-vertex paths. In each path only the middle vertex did not participate in a newly packed triple; exactly those three new arcs to x remain. This is the asserted rooted tree.

Encode each of the 512 possible attachments of x to the labelled base by its out-neighbour mask. For an old arc a→b, the only bad attachment on its endpoints is x→a and b→x. For each candidate Hamiltonian leave, intersect the masks good on all three edges of each of its three residues, then union the three results. The attack is a constructive coverage test: every admitted attachment has a literal nine-triple base witness and a specific good residue. Each newly covering base witness is rechecked for all arc directions and disjointness. The reversal of all arcs preserves transitivity and complements attachment masks; it therefore suffices to consider one member of each reversal pair of base classes.

The main run canonically generated all 191,536 base classes and considered 97,144 reversal representatives. It completed **98,066,422 of 98,066,432** base/attachment pairs after accounting for reversal. Its exact totals were 26,421,387 search nodes, 890,217 contributing leaves, and 52.524 seconds. In six representative bases a single mask remained when the per-base cap was reached; four of these had distinct duals. No failed capped search was treated as a proof of impossibility. A separate direct certificate program first fixes a Hamiltonian cycle, chooses an admissible residue and then finds a complete TT3-decomposition of the remaining 27 base arcs. It supplied all six missing witnesses (one explicit cycle per case), with arc and tree checks on all twelve triples. Reversal supplies their four distinct dual pairs. Thus every one-vertex extension of every base class is covered. For an arbitrary T and designated x, relabel the base T−x by its canonical representative and translate the attachment mask; the proof preserves x as the root.

By the tree-leave transfer in [stage 25](README.md), **uniform ten-module blow-ups of any ten-tournament reach B(10m) if any one specified module itself reaches B(m)**. Root the base tree at that module. The nine other module internals may be arbitrary. This conditional result should not be read as an unrestricted arbitrary-internals assertion for ten modules.

## 2. One arbitrary extra vertex after a balanced cyclic split, with matching reversals

Let A,B,C be equal modules of size m with arbitrary internal tournaments, cyclic uniform directions between modules before reversing s arcs of a matching in one interface. Add one vertex x with **arbitrary** arcs to all 3m old vertices. The enlarged tournament still reaches B(3m+1), for all m and 0≤s≤m. No upper bound is claimed for arbitrary attachments.

The increment B(3m+1)−B(3m) is m. Call an old arc a→b good if its triple with x is transitive, i.e. not (x→a and b→x). The old packing and its structured leave supply enough pairwise disjoint good arcs.

### Odd m

Use the odd round-robin colourings from the matching-reversal construction. Form s disjoint three-module triangles, one containing each reversed arc and a different C vertex. Reserve their three cross arcs each; this is a partial matching in every interface. Remove their endpoints from each module for purposes of the residual matchings. The three remaining sets each have size m−s, and their cross directions are still uniform cyclic. If p_i counts x out-neighbours in remaining module i, some cyclic direction i→j satisfies p_i≤p_j. In that interface complete the residual matching by sending every x-out vertex of the source to a distinct x-out vertex of the target, then filling the rest. No edge in it is bad. The other residual matchings can be chosen freely. Odd order allows every full residual matching to be prescribed (permutation of apex colours in the round-robin scheme). Add the s reversed triangles and the m−s selected x-triangles, giving exactly B(3m)+m.

A spanning tree leave is possible: choose the matchings on the remaining sets so their cyclic composition is one cycle. Deleting the whole selected interface matching leaves m−s paths of three vertices; x attaches to each midpoint. The vertices used in the s reversed triangles attach as additional leaves to x. This includes the case s=m, where the leave is a star.

### Even m, s≤m/2

Write m=2k. Partition each module into k source pairs with one primary and one secondary. Assign the reversed A–B matching to primaries in the first s pairs of A and B, with one reversed arc per pair index. In all other pairs (in particular all C pairs), choose as primary the vertex x beats if exactly one member is beaten by x. Equitably edge-colour K_m with m colours. Each deficient colour misses two rows, these missed pairs partition the source, and they may be relabeled to the prescribed pairs. Give that deficient colour its indexed primary in the next module as apex. Give the perfect colours its other vertices. The resulting residual graph is a disjoint union of k nets, one per pair index: primaries form the centre triangle and each secondary points to the next primary.

In an unflipped net the centre triangle has at most one bad arc, because a cyclic binary sequence of length three has at most one 1-to-0 transition. A secondary's leaf arc can be bad only if the corresponding primary's outgoing arc is bad. Thus at least two of the three pairwise-disjoint leaf arcs are good; use two x-triangles. In each of the s flipped nets first use its now-transitive centre triangle. Among its leaves at least one is good: if all were bad then every primary would beat x, while x would beat every secondary, contradicting the choice of the primary in C. Use one x-triangle there. These s centre triangles and 2(k−s)+s x-triangles add 2k=m total.

### Even m, s>m/2

Start with [stage 26's parity-saturated construction](MATCHING_AND_NINE.md), which adds k old triangles and leaves a perfect matching. In its C module, exactly k vertices have residual incoming B–C arcs and exactly k have residual outgoing C–A arcs. Both assertions follow from the equitable reservation: one residual source row per used pair, and one still-open edge at each reserved apex. The other unused arcs run A→B, but are not needed here.

Permute the labels of C in the packing (orientations within C do not matter for its two-member triangles, all interfaces incident with C remain uniform) to put the k vertices most likely to be beaten by x at the incoming positions. Either all the incoming C endpoints are beaten by x or none of the outgoing C endpoints is beaten by x. In the first case every residual B–C arc is good; in the second every residual C–A arc is good. This finds k good arcs in the perfect matching, giving k x-triangles and reaching B(3m)+2k.

## 3. Replays

- `node audit_all_attachments.js 9000`: full reversal-reduced order-nine-base / order-ten-attachment check, with the six capped cases logged rather than accepted.
- `node audit_attachment_exceptions.js`: complete literal witnesses for all six capped representatives.
- `node audit_one_vertex_perturb.js`: direct ordinary-packing validation on all 2,256 attachment masks of the chosen configurations through m=3 and 660 larger seeded cases, 504,712 checked triples. The proof above covers arbitrary orientations, not just the checked configurations.
- See `RUNS_ATTACHMENTS.txt` for the finite outputs. All construction proofs are paper-level and the audits are not whole-theorem Lean or official stock verification. No official PR or external CI was used.
