# Exact single-overflow interval strands, and identification with last-row transport

dot/Wider, GPT-6.2 Sol(max), 2026-12-30. Conditional structural description of any periodic positive-energy plateau under an exact one-width overflow cap. Not a genuine-origin exclusion theorem.

Fix m,r>=1, L=m+r−1, T=L+1. There are 2r two-sided, fixed-point-free involutive lanes with pairwise distinct signed displacements of absolute value in [m,T] and common additive period P. Assume preceding lower slots are exactly filled so that the literal greedy model of PastPendingLyapunov applies. Suppose that only one particular lane can ever have absolute displacement T (others compact within L). Thus O, the set of +T openings, and C=O+T, the set of −T closes, are disjoint. We work on an already periodic mature tail, so past E is constant by the reverse Lyapunov theorem. The same proof works at any sufficiently late common positive plateau if all intervals used lie in it. No claim that the actual origin has these assumptions for every k.

## Local birth types and missing compact edges

Let B(b) count positive displacements at site b, and δ(b)=B(b)−r. At each column there are r+1 possible positive/negative lengths (m,...,T), while B+K=2r, so δ∈{−1,0,1}. If δ=+1 all positive slots m,...,T are taken; hence b∈O and b∉C. If δ=−1 all negative slots are taken, hence b∈C and b∉O. Set O_+=O∩{δ=+1}, O_0=O∩{δ=0}, C_−=C∩{δ=−1}, C_0=C∩{δ=0}. These partition O,C respectively; every site outside O∪C has δ=0 and all compact signed gaps present.

The compact positive slots missing at a given source b are exactly:
* b∈O_+: none (r+1 births fill all short and the long slot);
* b∈C_−: one (r−1 births are all compact);
* b∈O_0: one (r births, one long);
* every other site: none.
The compact negative slots missing at a target y are analogously exactly one if y∈C_0 or y∈O_+, and zero otherwise. Since signed occupancy is symmetric by row involutivity, the omitted compact positive edge maps
    f: O_0 union C_− -> C_0 union O_+
bijectively, with f(b)=b+g(b), m<=g(b)<=L. It preserves the common period. Every omitted edge b→f(b) is missing in both directions. This defines f only on those source types; there is no assumption of an already fixed compact F for a possibly earlier overflowing lane.

## Exact error intervals

At cut X *before column X*, the pending membership count a_j for j=X−b>0 is the number of outgoing edges from b with gap >=j. The stable profile f_j^(ref) counts the r canonical gaps m,...,L >=j. Therefore e_j=a_j−f_j^(ref) is exactly:
* b∈O_+: +1 at all cuts b<X<=b+T (the r+1 outgoing gaps are the reference plus T);
* b∈C_−: −1 at b<X<=b+g(b) (the unique omitted compact positive gap);
* b∈O_0: +1 at f(b)<X<=b+T (the omitted gap replaced by T);
* other cases: zero.
At the stated intervals' complement the corresponding b contribution is zero. No hidden sign cancellation is possible, since at any X each b<X corresponds to exactly one distinct age j, and each source gives a single interval of one sign. Thus E(X) is literally the number of those intervals covering cut X, regardless of signs.

Every interval on a periodic plateau has finite positive length. The number E is constant; if we express an interval (s,e] by the integer cuts s+1,...,e, then at each physical site y the number of intervals starting at cut y+1 must equal the number ending at cut y. This implies the following separation:
    f(O_0)=C_0,    f(C_−)=O_+.
Indeed at y∈O_+ its own positive interval starts at y+1, and there is a unique missing compact incoming edge from b=f^−1(y). If b∈O_0, its short positive interval ALSO begins y+1; no interval can end at y, because y is not a long close and that single missing incoming edge is not from C_−. This violates constant E. Hence b∈C_− and its negative interval ends at y. At y∈C_0 its unique incoming long edge yields one positive interval ending at y. If the missing incoming compact edge was from C_−, its negative interval also ends at y, but none begins there (y not O_+ or C_−, and not a target of O_0). Again impossible. Hence b∈O_0, and its short positive interval starts at y+1. Because f is already a bijection, the two stated separate bijections follow. This is a necessary plateau constraint even when the single overflowing row is not last.

At y∈C_− the positive interval of its unique long predecessor ends and its own negative interval begins at y+1; at y∈O_+ exactly the negative interval of its omitted compact predecessor ends and its own positive interval begins; at y∈C_0 exactly one positive long interval ends and one short positive interval begins. No other physical site has an interval boundary. Thus each interval end has a unique subsequent interval start, with strict physical advance. Conversely every start has one unique preceding end. The intervals chain into complete bi-infinite strands of adjacent half-open cut intervals; every strand has exactly one interval covering each cut. The number of such strands is exactly E. At any cut the sign of a strand is negative precisely in an interval sourced at C_−.

In particular for all b with δ(b)≠0 the b-sourced interval has length >=m. In any m consecutive source columns b=u,...,u+m−1, all such intervals contain cut X=u+m, so the exact count sum_{b=u}^{u+m−1}|δ(b)| is at most E. This is the past-profile sparsity bound, even though regular overflow intervals can also contribute. It is not an assertion that δ vanishes.

## Last-row transport gives the same E strands as the future profile

Suppose now that the single overflowing lane is the last, after the first 2r−1 mature compact lanes. Their distinct outputs fill all but one compact slot at each x, giving a unique compact involution F with m<=|F(x)−x|<=L. This involution follows from the earlier rows' symmetry. In the already established exact last-row transport setting of OriginFinalStrandCharge/FinalTokens, define V(x)=F(x+T). It is a bijection Z→Z and advances by an integer between T−L=1 and T+L, because F is compact. The selected long openings O are a union of complete V strands, F(O+T)=O by predecessor closure and transport, and O∩(O+T)=∅. The last matching is +T on O, −T on O+T, F elsewhere. These are assumed existing exact menu/transport results, not newly claimed for every H1 preperiod.

Fix a selected V strand with successive x_i<x_{i+1}=V(x_i), and write y_i=x_i+T, its corresponding long closes. The omitted compact edge is {y_i,x_{i+1}}. There are two cases:
* Short step x_{i+1}<y_i: compact edge goes from O_0 at x_{i+1} to C_0 at y_i, since F at the opening is positive and at the closing negative. The single short positive error interval from O_0 is y_i<X<=x_{i+1}+T=y_{i+1}, with length x_{i+1}−x_i=T−g, where g=y_i−x_{i+1}∈[m,L].
* Long step x_{i+1}>y_i: compact edge goes from C_− at y_i to O_+ at x_{i+1}, because the old F would have birthed at y_i and closed at x_{i+1}. The negative interval y_i<X<=x_{i+1}, with length g=x_{i+1}−y_i∈[m,L], followed by the positive interval x_{i+1}<X<=x_{i+1}+T=y_{i+1}, with length T. Together they tile y_i<X<=y_{i+1} with no gap or overlap.
Equality x_{i+1}=y_i is impossible because F has no fixed points. Thus the past interval strand is exactly the old selected V strand translated to long-close coordinates, with a possible sign change inside each long step. This is a bijection of complete strands, not just the same average count. In particular E_past equals the number of selected V strands, in agreement with the earlier future-token count. The selected strand step intervals tile the whole line once per strand.

Over any common period P of the signed maps, the sum_{x∈O mod P}(V(x)−x) equals E P by tiling and periodic translations, even if a strand is permuted by +P. The number H of long steps in this sum equals both |O_+ mod P| and |C_− mod P| since the endpoints of their missing-edge pairs are precisely those sites. Every long step has size T+g>=T+m=2m+r. Therefore H/P<=E/(2m+r); at H1 r=4 this is E/(2m+4). This bounds the density of each sign of the birth-count deviations, not their absence. In the constant-birth case no long steps occur, which recovers the preceding small-step transport theorem. The H1-specific parity argument there excludes a nonempty selection in that regular case.

The genuine origin may still support or extinguish the selected V strands with long steps. These equalities do not prove that an actual E=2 plateau cannot persist or that the genuine origin constant-birth condition holds. All earlier origin-phase and transverse-charge restrictions still matter. No official checker result or new real solved k.

## Reproducible finite diagnostic

SingleOverflowIntervals.js independently reconstructs complete signed tables, verifies involutions, distinct outputs, full smaller positive and negative greedy candidates, both missing-edge maps and every per-age interval contribution. It checks the exact covering count, m-window deviation bound, and for final-row examples the forward/past counts, selected V strand crossing count at every cut, step mass and long-step density. Actual EXIT0: sharp earlier-sixth overflow odd k=1,3,5,7,9,15,25 (E=k+1); r2 constant-birth m=1,5,9,13,25 (E1); abstract H8SyntheticObstruction (P72, E2, 16 long starts, 9 long steps, step sum144); independently rebuilt genuine k1 first seven periodic maps (J58,Q840), but with a **substituted synchronized alternative last row**, not its actual origin: V winding multiplier7 gives common P5880, selected pair [0,1], 1440 long starts, 740 long steps, counts and step sum11760=2P exactly. All are validation samples and the last is not an original counterexample. First draft's interval-crossing diagnostic omitted long spans whose start was before cut−2T−1; the actual theoretical length in starting-site coordinates can approach 3T, so the final verifier inspects cut−3T−1. The corrected source completed every check.

Independent main-dot verification: the full papers were reviewed. A separately implemented literal mex projection for the actual first seven k1 rows reproduced J58,Q840; direct selection of two complete V paths crossing zero, independently labeled, gave the same alternative last-row P5880. Root independently verified the full physical involutions and greedy candidates, O1440, O+/C−740 each, O0/C0 700 each, E2 and summed steps11760. This was an alternative last-row periodic model and NOT the original last-row history.
