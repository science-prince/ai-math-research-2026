# Exact integer origin charges recover every final active transport strand

dot/Wider, 2026-12-30. General conditional paper theorem for the one-hole final exterior matching, improving a scalar crossing-parity restriction to a complete vector of integer origin conditions. This does not derive universal nonnegative charges from the original mex prefix, nor prove the full H1 induction.

Let F:Z→Z be the fixed-point-free periodic compact residual involution after seven mature exterior rows, with |F(x)−x|≤L. Write T=L+1 for the newly allowed length, and V(x)=F(x+T) for its strictly advancing bijective transport with bounded positive gaps. Its finitely many complete increasing strands A_j partition Z; write ℓ(x)=j if x belongs to A_j. Define B_j=A_j+T. By transport invariance F(A_j)=B_j and ℓ(F(x))=ℓ(x−T). Each A_j is disjoint from B_j: otherwise x and x−T would lie on the same V strand for some x. The successor V(x−T)=F(x) of x−T on that strand must be ≤x, since x−T<x and x is a strand site. Equality is impossible since F has no fixed points. But then V(F(x)−T)=F(F(x))=x, with F(x)−T<x−T<x, contradicting that F(x)−T is the immediate predecessor of x on its strand. This proves disjointness without a graph assumption.

Let H:Nat→Nat be the actual final high-color involution without loops, governed by exact menu {F(x),x±T} beyond some cut and literal greedy. The forward transport lemma implies its long-start set eventually equals a union of full V strands, selected indicators u_j∈{0,1}, with the union O independent from O+T=F(O). The actual tail is H(x)=x+T on O, H(x)=x−T on O+T, and H(x)=F(x) elsewhere. For the following proof assume only this exact mature relation (derived earlier), not H periodicity or arbitrary-phase origin reachability.

Define for every integer x the vector weight
    w(x)=e_{ℓ(x)}−e_{ℓ(x−T)},
so coordinate w_j(x)=1_{A_j}(x)−1_{B_j}(x). Here e_j denotes the jth coordinate unit vector (not the earlier cross-path parity notation). For any integer cut X≥0 define the actual origin charge over forward births by
    D_j(X)=Σ_{0≤x<X, x<H(x)} (w_j(x)+w_j(H(x))).
This includes the whole pair for every birth before X, even if its target is still pending. It is a finite integer calculation directly from the actual row, with labels supplied by the mature periodic continuation on all integer coordinates. No actual historical edge is replaced in this sum.

Let p_j=|A_j∩[−T,0)| and q_j(X)=|A_j∩[X−T,X)|. Since B_j=A_j+T, subtraction of the two shifted integer intervals yields
    Σ_{0≤x<X} w_j(x)=q_j(X)−p_j
at any X≥0 (including X<T, by cancellation of overlap). Partition actual H edges whose smaller endpoint is below X into internal pairs and crossing pairs. Every vertex below X appears exactly once (no loops) and crossing pairs additionally contribute their future endpoint in the birth sum. Consequently
    D_j(X)=q_j(X)−p_j + W_j^H(X),
where W_j^H(X)=Σ_{0≤x<X≤H(x)} w_j(H(x)) is a signed weighted count of pending future endpoints.

## Reference compact matching signed pending weight

For a V strand A_j list its sites x_i in increasing integer index (i∈Z), x_{i+1}=V(x_i); set y_i=x_i+T∈B_j. Reference F pairs x_{i+1} with y_i, and A_j,B_j disjoint. All reference edges incident to A_j or B_j belong to these pairs. For an oriented edge a→b, signed crossing at X is 1_{a<X}−1_{b<X}. Its contribution to the weighted pending sum (w_j of the larger endpoint if straddling) in an A_j→B_j oriented F edge is the negative of that signed crossing (forward future endpoint in B_j has −1, backward future endpoint in A_j +1). The sum of signed crossings of x_i→x_i+T is q_j(X), whereas the sum of the change 1_{x_{i+1}<X}−1_{x_i<X} as i runs is −1, since exactly one V step straddles X. Thus signed F crossing from A_j to B_j equals q_j(X)−1, and
    W_j^F(X)=1−q_j(X),
where W^F counts reference crossing edges in Z. All these signed crossing sums are finite because all displacements are bounded; the displayed telescoping difference is supported on a single edge.

## Exact change from all selected strands

On selected strand A_C, H replaces each old F edge x_{i+1}↔y_i by new long edge x_i↔y_i (all other edges unchanged). Take a sufficiently late cut X where bounded displacements ensure every actual H crossing has both endpoints in the mature region. For each selected strand exactly one i has x_i<X≤x_{i+1}. For every other i, if both x_i,x_{i+1}<X, both replacement edges either share the same future endpoint y_i≥X or both are internal; if both x_i,x_{i+1}≥X, also y_i=x_i+T≥X and neither crosses. Thus only the single straddling V edge changes weighted pending. If y_i≥X, the new edge crosses and the old one is entirely above, giving change w(y_i). If y_i<X, the new edge is internal and the old edge crosses, giving change −w(x_{i+1}). In both cases it is the same vector
    e_{a(C,X)}−e_C,   a(C,X)=ℓ(y_i):
indeed ℓ(y_i−T)=ℓ(x_i)=C, and ℓ(x_{i+1}−T)=ℓ(F(x_{i+1}))=ℓ(y_i). This remains true if one endpoint equals the cut, by the inclusive future convention.

Independence of O implies the replacement pairs for distinct selected strands are vertex-disjoint (their A sets and F(A) images disjoint, and O∩F(O)=∅), and a(C,X) is never selected. The latter follows because y_i∈F(A_C)⊂F(O), disjoint from O. In particular there is no self incidence (also shown for all strands in the first paragraph). Summing the changes gives the exact late-cut charge formula
    D_j(X)=1−p_j−u_j + Σ_{C: a(C,X)=j} u_C .
A selected j has u_j=1 and zero selected inflow; an unselected j has u_j=0 and nonnegative selected inflow. Thus
    u_j=1 iff D_j(X)<1−p_j,
and when selected D_j(X)=−p_j exactly. This recovers the entire real-origin long-start vector, not only its parity. It is valid even for inactive strands that contact other active strands, so their historical non-A-to-B discrepancy count need not be finite as a raw count. The formula instead uses the properly signed *finite birth sum* D_j(X); it may vary periodically for inactive strands through the varying neighbour a(C,X) at different late cuts. Its negative-deficit indicator is constant, and active counts themselves constant. Since F is periodic and a common translation multiple fixes each strand, the late D_j(X) is periodic with that multiple. No constancy of individual inactive charges is asserted when inflow varies.

This gives a new exact origin inequality sufficient and necessary for eventual final compactness, under the one-hole mature hypotheses:
    D_j(X)≥1−p_j for every strand j at one sufficiently late cut X.
If the genuine origin can be shown to enforce that bound, all active strands are absent and the final exterior row is bounded by L. The earlier synchronized-tail synthetic counterexamples demonstrate that this inequality cannot be obtained merely by imposing global even crossing parity. It remains to prove or predict the origin charges directly from the literal mex construction for arbitrary k. No original completion, stock checker or extra finite k.

## Genuine and nonempty synthetic diagnostics

The companion OriginFinalStrandCharge.js directly replays the literal center-two absolute mex through row t+7 for already certified actual k1 and k2, detects an exact repeat of the full used-mask vector (not a digest criterion), checks complete preceding coverage, reconstructs F and the V strand labels by winding, and evaluates the actual forward-birth D vector from the original x=0 through the mature cut J. Independently computes the reference and actual weighted pending vectors, the unique V cut-crossing arc for each selected strand, and the predicted incidence balance. All actual birth sums are compared to the prediction exactly.
- k1: J=134, Q=840, T=8, p=(0,0,0,0,1,1,2,4). Actual D=(1,1,1,1,0,0,−1,−3)=1−p, all active indicators zero.
- k2: J=222, Q=50400, T=12, p=(0,0,0,0,3,1,2,1,1,1,2,1). Actual D=(1,1,1,1,−2,0,−1,0,0,0,−1,0)=1−p, all active indicators zero.
These are tests of the new origin charge identity at known genuine clean widths, not new width proofs.

To exercise the nonempty case, the same code uses the explicit abstract H8SyntheticObstruction table (active labels 3,7 among eight 0-based strands). It repairs the four positive endpoints 0,2,3,7 whose periodic mates were negative by pairing them as 0↔2,3↔7, yielding an artificial Nat involution with the exact same mature tail. This repair is *not* a literal center-two mex prefix; it only tests the mathematical identity for a nonempty selected union. At nine cuts 8,9,10,15,20,40,72,73,144, it independently compares the repaired origin birth sums, predicted vector, and weighted pending. In each case D deviates by −1 from 1−p exactly at active labels 3,7, whereas all inactive deviations are nonnegative and can vary with the cut (e.g. the selected arcs target labels 0 and1 at cut8, labels6 and5 at cut72). The nine full records appear in the log.

Exact diagnostic SHA256 e20173ab0dab595b10e2785e562dac1a7e4e5d284f719de5e1156b4c1bee40a5, actual JS_EXIT=0, reproduce node OriginFinalStrandCharge.js. The JSON field q is the window count vector; q as a row index is not in the output because this key is deliberately overwritten by the charge record (actual final row index is t+7). The identity proof above does not depend on the finite samples. No official stock.
