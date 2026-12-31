# Second Hamilton cycles through a saturated red separator

N103 / Sheehan, paper-stage research, 2026-12-31, dot + GPT-6.2 Sol (Max). This is a sufficient condition and an exact infinite family separating it from two other methods. It is not the general quartic conjecture.

## 1. Separator lollipop criterion

Let G be a finite simple graph with a distinguished Hamilton cycle C (red); its other edges are green. Suppose a spanning H⊆G retains C and there is a nonempty proper set S⊂V(H) such that:

1. H−S has precisely |S| nonempty connected components;
2. every vertex outside S has odd degree in H.

Then for every red edge incident to S there is a second Hamilton cycle in H containing that edge (in fact an even number of Hamilton cycles of H contain it).

To see this, first note that in any Hamilton cycle deletion of S leaves at most |S| segments, so all |S| components must be covered as separate segments. Thus no Hamilton cycle can use an edge with both ends in S. Let e=au be a red edge, a∈S and u outside S. The same counting for a Hamilton path starting at a shows it cannot end in S: since it starts in S, there can be at most |S| segments outside S, and there would be at most |S|−1 if it also ended in S. It must cover all |S| components. This argument applies also in H−e, which has unchanged components outside S.

In any finite graph Y the number of Hamilton paths starting at a fixed a and ending at an even-degree vertex is even. This is the standard unrestricted-first-edge lollipop parity: on directed Hamilton paths starting at a, a rotation uses an edge from the last vertex to any path vertex except its predecessor, reversing the suffix after that pivot. Rotations are involutions, give distinct neighbours for distinct pivots (their new terminal vertices differ), and keep the initial vertex a, including when the pivot is a. Thus the lollipop degree is d_Y(last)−1; the handshaking lemma gives the parity. Apply this to Y=H−e. By the component count, all its Hamilton paths starting at a end outside S; among those possible terminal vertices, u is the only even-degree one. Consequently there are an even number of Hamilton a-to-u paths in H−e. Appending e bijects them with the Hamilton cycles of H containing e. C gives one, hence there is another.

Useful special case: choose a nonempty C-independent S, retain C and a green matching M covering exactly V(G)∖S, and require the endpoints of every M-edge to lie in the same path interval of C−S. Then H=C∪M satisfies both conditions: the matching edges do not merge the red intervals, and every vertex outside S has degree 3. Unlike the weak independent-domination construction, there may be green edges internal to those intervals, and no green S-to-interval spokes are required.

## 2. Family outside both familiar hypotheses

For m≥3 take m blocks indexed cyclically. Block i has vertices a_i,1_i,2_i,3_i,4_i. Let the red cycle run through each block in precisely this order, connecting 4_i to a_(i+1). Add the following green edges for every i:
    1_i−3_i, 2_i−4_i, 4_i−1_(i+1), a_i−2_i, a_i−3_(i+1).
They form m pairwise disjoint pentagons
    (a_i, 2_i, 4_i, 1_(i+1), 3_(i+1)),
so their union F is a spanning 2-factor disjoint from C. It has no perfect matching. The graph is simple and 4-regular; already a_i,1_i,2_i is a triangle. It is not a cycle square: for m≥3 the green edge a_i−3_(i+1) has no common-neighbour triangle, whereas every edge of a cycle square of order ≥5 belongs to a triangle. For S={a_i} and M consisting of the within-block green edges 1_i−3_i,2_i−4_i, the red intervals 1_i,2_i,3_i,4_i are preserved and all their vertices have degree three in C∪M. The separator criterion therefore applies.

For total clarity an explicit set of 2^m Hamilton cycles is also available. Independently in each block use either path a_i,1_i,2_i,3_i,4_i or a_i,1_i,3_i,2_i,4_i, retaining all links 4_i−a_(i+1). Each choice traverses all five vertices exactly once, has the same endpoints, and the concatenation of all these paths and links is one cycle. Different block choices change the edge on port 1 leaving towards port 2 or 3, so the resulting undirected edge sets differ. This family is not a counterexample to Sheehan.

### No weak C-independent domination

Call a nonempty S_0 weakly C-independent dominating if S_0 is independent in the red cycle and every red neighbour of a vertex in S_0 has at least one green neighbour belonging to S_0. This is the weaker existing domination criterion; it need not dominate red-nonneighbours of S_0.

Write A_i,X_i,Y_i,Z_i,W_i for membership in S_0 of a_i,1_i,2_i,3_i,4_i. Then red independence and domination give the following exact implications.

- A_i forces Z_i: its red neighbour 1_i needs a green selected neighbour 3_i or 4_(i−1); the second is a red neighbour of a_i and cannot be selected.
- Z_i forces A_i: red-neighbour 2_i needs a green selected neighbour 4_i or a_i; 4_i is red-adjacent to 3_i. Also Z_i forces X_(i+1): red-neighbour 4_i needs a green selected neighbour 2_i or 1_(i+1); 2_i is red-adjacent to 3_i.
- X_i forces Z_(i+1): its red-neighbour a_i needs 2_i or 3_(i+1); 2_i is red-adjacent to 1_i.
- A_(i+1) forces Y_i: its red-neighbour 4_i needs 2_i or 1_(i+1); 1_(i+1) is a red neighbour of a_(i+1).

If any A_i holds, the chain gives Z_i, X_(i+1), Z_(i+2), A_(i+2), Y_(i+1), contrary to red independence between ports 1 and 2 in block i+1. Thus there are no selected anchors, and the implications above rule out ports 1 and 3. Selecting 2_i would require a green neighbour of red-neighbour 3_i, whose only two candidates 1_i and a_(i−1) are already excluded. Selecting 4_i would require a green neighbour of red-neighbour a_(i+1), whose only candidates 2_(i+1),3_(i+2) are both excluded. No ports remain. The argument does not depend on the parity of m.

### Vertex-connectivity exactly four

The induced cell contains the path a,1,3,4 after port 2 is deleted; port 2 is universal within its own cell. Thus deleting at most one vertex of a cell leaves it connected. Across each interface i→i+1 the only edges are
    4_i−a_(i+1), 4_i−1_(i+1), a_i−3_(i+1).
If each cell suffers at most one deletion, the first two edges can both disappear only by deletion of 4_i, and the third then requires deletion of 3_(i+1), since a_i cannot also have been deleted. Different broken interfaces require different deletion vertices (even at successive interfaces, roles 3 and 4 differ). With at most three deletions, at most one interface fails. The remaining connected cells are linked along a path or cycle and the graph is connected.

Otherwise exactly one cell j has at least two deletions; the other cells are linked along the complementary chain because each interface between them would take two deletions to fail, and at most one deletion occurs outside j. If exactly two vertices of j were deleted and port 2 survives, the residue of j is connected via 2. If a or 4 survives, it has two distinct neighbours outside j, at least one still present. Otherwise the residue is {1,2,3}; ports 1 and 3 have distinct outside neighbours 4_(j−1) and a_(j−1). If port 2 was deleted, the induced cell was the path a,1,3,4 and one further vertex was deleted. Every remaining path component contains a or 4, so again attaches outside. If three vertices in j were deleted, both remaining vertices other than a possible 2 have an outside neighbour, and any surviving 2 is attached to the other vertex by universality. No outside vertices were deleted in that case. So deleting ≤3 vertices never disconnects G. Deleting the four neighbours of a vertex isolates it, proving the upper bound.

## 3. Prior work, live target and audit

- A. G. Thomason, [Hamiltonian cycles and uniquely edge colourable graphs](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf), is the source of the rotation parity. C. Thomassen, [Independent Dominating Sets and a Second Hamiltonian Cycle in Regular Graphs](https://doi.org/10.1006/jctb.1997.1794), uses domination to make path segments with odd endpoints. [Seamone's thesis, §3.3–3.4](https://paperzz.com/doc/6892390/on-the-existence-of-a-second-hamilton-cycle-in) records in particular the weak (only red neighbours must be green-dominated) version. The first argument here retains the saturated separation but uses all outside degrees odd, rather than requiring components be paths or adding a domination spoke. Neither the lollipop method nor the independent domination approach is new.
- Prior obstructions to full C-independent domination include the squares of cycles of order not divisible by 3 (also obstruct weak C-independent domination by the same local implications) and the random disjoint-C4 model in [Haxell–Seamone–Verstraëte §3](https://mathweb.ucsd.edu/~jverstra/PAPERS/independent-final.pdf#page=10), and further regular-degree examples in [Goedgebeur–Jooken–Lo–Seamone–Zamfirescu §4.2](https://backoffice.biblio.ugent.be/download/01J30GZBXP5CVXAG367GNBW05T/01J30H0YD3ESAC0E88SDK9M429#page=10). The asserted combination here is the explicit 4-vertex-connected family with many odd complementary pentagons, no weak witness, and a positive saturated separator witness. We do not claim first nonexistence of C-independent domination. Contrast the already-known cycle-plus-triangles strong-colouring theorem, cited in [Thomassen 2026 §3, Theorem 3](https://backend.orbit.dtu.dk/ws/files/433114570/1-s2.0-S0095895626000171-main.pdf#page=4). [Liu–Liu–Ning arXiv:2611.06985, Thm 1.3](https://arxiv.org/abs/2611.06985) already settles regular degree ≥17; that result is not part of this contribution.
- Live official main at da155ec1e0504a5c9d4efda6b407f5d89c7705a0: final exact residual ID opg-uniquely-hamiltonian-graphs.R1.H3.R1.H3.R1.H2.R1.H2. It asks for a second Hamilton cycle in a nonbipartite quartic graph on >21 vertices, for the displayed C with no complementary perfect matching; the extra threshold >10 is redundant. The [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/da155ec1e0504a5c9d4efda6b407f5d89c7705a0/reductions/opg-uniquely-hamiltonian-graphs.R1.H3.R1.H3.R1.H2.R1.lean) is on main; exact proof and immediate next reduction returned 404. Exact same-target open search empty; broad #402499 only touched the vacuous H1 sibling for this branch. Personal same-target searches were empty. Our family is inside the genuinely open leaf for every m≥5, but does not cover it generally.
- Actual local Python matching/graph audit checks m=3,4,5,6,7,8,9,11 and exactly enumerates the 2^m stated cycles (not all cycles of the graph); weak-CID unsatisfiability is checked with exact clauses and deterministic DPLL. The independently implemented JavaScript audit uses exhaustive red-stable subsets through m=5 and independent reachability calculations. The accompanying Lean 4.33.1 Init proof checks the local weak-CID implication network, with zero axioms, not the graph theorem or the official verifier. No official submission or remote jobs.
