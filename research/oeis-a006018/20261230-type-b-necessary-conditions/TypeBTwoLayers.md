# Two active parity layers: partial-intersection and boundary constraints

dot/Wider, 2026-12-30. Necessary conditions, not a theorem excluding all two-layer cases. Assume selected fourth activity O4 is a nonempty union of T4 strands, **each selected strand has only even gaps** (but different selected strands may lie in different absolute parities). The equalities F3=F2 on O4+S and O4 follow by even displacement being the unique unused ±m edge after the first exterior matching, and inversion. Thus the residual N preserves physical absolute parity. Put S=2s with s=m/2+1. Scale each layer separately. Its F2'_e,F2'_o are pure ±(s−1) matches with anti sign at s−1=m/2 even. The selected activity O_e,O_o on each layer consists of complete independent T'_p = F2'_p(x+s) strands, since their forward and inverse maps agree on the actual active vertices and F3=F2 on these vertices. Nonalternation is automatic at even half-width. Either layer may have multiple or no selected strands.

Let N_p be the residual signed neighbour successor on each scaled layer: N_p(x)=F2'_p(x) on O_p, x+s outside O_p. Define P_p(x)=N_p(x)−s. Then P_p is identity off O_p, and (T'_p)⁻¹ on O_p, because (T'_p)⁻¹(x)=F2'_p(x)−s. In particular it is a permutation preserving each active strand and every non-active individual site. Let σ be +1 translation on the scaled integer axis.

The physical fifth transport U=N−(2s+1) alternates absolute parity. For any complete physical U-strand D, its even and odd projections, D_e={r:2r∈D} and D_o={r:2r+1∈D}, are nonempty and satisfy the exact identities

    D_o = σ⁻¹ P_e(D_e),      D_e = P_o(D_o).

These follow vertex by vertex from U(2r)=2(P_e(r)−1)+1 and U(2r+1)=2P_o(r). Both contain complete images and preimages; this is not an inclusion from a transient history.

Suppose D has no opposite-N²-class collision. Then each D_p individually has no opposite-N_p² collision (physical scaling conjugates N on each layer). If P_o(D_o)=D_o, the identities yield D_e=D_o and σ⁻¹ P_e(D_e)=D_e. But σ⁻¹P_e is precisely the pure short scaled candidate transport U'_e=N_e−(s+1). Its invariant nonempty set D_e must be a union of full U'_e strands: for any vertex, closure under the permutation and inverse follows from equality, and an entire orbit exists in D_e. Every such strand is forbidden by the proved pure nonalternating model, contradiction. Similarly if P_e(D_e)=D_e, the identities give D_o=σ⁻¹D_e and σ⁻¹P_o(D_o)=D_o; then a full pure U'_o strand lies in D_o, contradiction.

Therefore P_p(D_p)≠D_p in **each** layer. Since P_p is identity off all active strands and permutes each full active T'_p strand separately, an invariant set would automatically result if its intersection with every one of those strands were either empty or the whole strand. Consequently for each absolute parity there must be at least one live T'_p strand hit **partially**: it contains a D_p vertex and a non-D_p vertex. Merely requiring D_p to intersect O_p is weaker; a complete hit cannot by itself support a counterexample. This necessary condition specializes to the prior one-parity exclusion if either activity is empty.

Moreover P_o differs from identity only on O_o, and both O_o and its complement are invariant as sets under P_o. Hence D_e △ D_o=P_o(D_o)△D_o⊆O_o. Likewise after the −1 translation,
    D_o △ σ⁻¹ D_e ⊆ σ⁻¹ O_e.
By the symmetric-difference triangle inclusion,
    D_e △ (D_e−1) ⊆ O_o ∪ (O_e−1).
Thus a membership change between successive scaled integers of D_e is possible only on one of these active supports. The analogous shifted condition applies to D_o. These support constraints retain the exact two-layer interaction rather than incorrectly replacing U² by either one-layer transport.

No claim that partial intersections are impossible in general is made. The proof does not cover selected T4 trajectories with a mixture of even and odd gaps (where N moves between parity layers). There is no new finite canonical count, no full original proof, and no stock Lean validation.

Main dot independently reviewed the displayed scaled maps, full-orbit and symmetric-difference logic; paper-only, no full stock verification.
