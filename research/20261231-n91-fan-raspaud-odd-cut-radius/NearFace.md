# Tight-face blocker stability: the next two overlap levels

Supplement to [the fixed-matching deletion result](OddCutCapacity.md), 2026-12-31, dot + GPT-6.2 Sol (Max). This refines the obstruction for one already chosen x-tight second matching. It does not prove the whole Fan–Raspaud conjecture or the unbounded official H2.

## Quantitative Tutte slack

Keep the notation of the original note. In particular P is a perfect matching in a finite cubic graph, C=G−P, 5≤h=h(P)<∞, a=(h−1)/2 and w assigns 1 on P and a on C. Let Q be x-tight, where x=w/h, so Q crosses every weight-h odd cut precisely once. Let F=P∩Q, f=|F|, and suppose G−F has no perfect matching. Choose any Tutte witness S, let s=|S|, and let O be the union of the t=s+2r odd components of (G−F)−S. Here r is a positive integer.

For each such component X, write p_X=|P∩δ(X)| (positive odd), c_X=|C∩δ(X)|=2d_X (even), e_X=w(δ(X))−h (nonnegative even), and f_X=|F∩δ(X)|. Call X pure if d_X=0 and mixed otherwise. Define:

- A and B: numbers of mixed and pure components. E_A,E_B: sums of e_X in the two types.
- ν=Σ_mixed(d_X−1)≥0 and M=s−Σ_mixed d_X=s−A−ν≥0. The second inequality follows since every C boundary edge of an odd component goes to S and S has just 2s C incidences. Thus B=2r+ν+M.
- U=hs−w(S,O)≥(h−1)M: the S-incidence slack contains 2M unused C half-edges of weight a, including both incidences of an edge with both endpoints in S.
- J is the number of F incidences at the boundaries of the odd components from F-edges with both endpoints outside S. R=2f−J≥0. Then
      J=2hr+E_A+E_B+U,  E_A+E_B+U+R=2(f−hr).
  The first identity counts the odd-component boundary weights as w(S,O)+J, with F-edges to S counted only in w(S,O), and F internal to one component not counted at all.
- τ is the number of pure components whose entire cut is contained in F. Multiple components may give the same cut; τ counts components, not distinct cut edge sets. Let ℓ_A,ℓ_B count the components of each type with e_X>0; then 2ℓ_A≤E_A and 2ℓ_B≤E_B.
- g is the number of S vertices whose Q mate-edge is in F. Every F-edge meeting S contributes 2 to R, so g≤R. The other s−g S vertices choose C-edges in Q. At most 2M of these choices do not hit a mixed component. Thus the sum of the mixed Q∩C boundary counts is at least s−g−2M (the inequality is harmless if this is negative).

**Claim.** With these definitions,
    f + τ ≥ (h+4)r + ν + M.

For a tight mixed component Q crosses once. For a loose mixed component,
    |Q∩δ(X)| ≤ p_X+2d_X = 3+e_X−(h−3)(d_X−1).
A tight mixed component has p_X=1,d_X=1, so the latter loss term is zero there. Thus summing and subtracting the C incidences shows
    f_A:=Σ_mixed f_X ≤ A+E_A+2ℓ_A−(h−3)ν−(s−g−2M)
                     ≤ R+M+2E_A−(h−2)ν.
For a pure component, the Q crossing count equals f_X and is odd. A tight one has f_X=1 and cannot be entirely covered because p_X=h≥5. A loose unsaturated one has f_X≤p_X−2=h+e_X−2. A loose saturated one adds just two to that bound. Therefore
    f_B:=Σ_pure f_X ≤ B+(h−3)ℓ_B+E_B+2τ.
Since J≤f_A+f_B, the two inequalities and the exact identity for J give
    2(h−1)r ≤ R+E_A+(h−3)ℓ_B+2τ+2M−U−(h−3)ν.
Use R+E_A≤2(f−hr)−E_B, E_B≥2ℓ_B, and 2M−U≤−(h−3)M, then use ℓ_B≤B and h−5≥0:
    2(h−1)r ≤ 2(f−hr)+(h−5)ℓ_B+2τ−(h−3)(ν+M)
             ≤ 2(f−hr)+2(h−5)r+2τ−2(ν+M).
Rearrange to obtain the claim.

## Consequences and exact limits

1. If f≤h+3, then r=1, since f≥hr by the slack identity and h+3<2h. Any blocker must have τ≥1. The size of a saturated pure cut is odd, ≤f, and cannot be h by x-tightness, so it is exactly h+2. In particular **a sparse overlap of size at most h+3 is avoidable** (h=5 permits eight) and a blocker of size h+2 or h+3 must contain a whole (h+2)-edge all-P odd cut.
2. At f=h+2, τ≥2+ν+M=B. Since τ≤B, every pure component is saturated. Each of their cuts is exactly F, since it is a subset of F of the same size. There cannot be more than two of these pairwise disjoint components: any one F-edge must cross each of the pure shores, with only two endpoints. There are therefore exactly two, ν=M=0, and every F-edge joins them. Their union is an entire connected component of G; if G is connected, G−F has simply those two odd components. This resolves the h=5 slack-4 possibilities, including c≥4 (ν>0) and missing S–C incidences (M>0), without needing to silently discard them at the start. At f=h+3, only existence of a saturated pure cut is claimed.
3. Conditional order boundary: if n=2h(h+2) and some edge of P belongs to no (h+2)-edge all-P odd cut, an FR triple exists. This includes any edge of P which is a chord of a C-cycle. Otherwise, if no triple existed, all positive-support Q in a decomposition of x would have f≥h+2, yet their mean f is exactly h+2. All would therefore have f=h+2 and F itself an odd cut, by (2). The indicated edge of P could not be in any summand, contradicting its x-marginal 1/h. This is conditional, **not** an unconditional theorem for n=70 or n=78.

## An x-tight Q really can first fail at h+2

For every odd h≥5 there is an exact connected bridgeless simple cubic example on 4h+2 vertices, with h(P)=h and an x-tight Q whose overlap with P is an entire h+2 odd cut. Thus the universally avoidable range for arbitrary x-tight Q cannot be extended past h+1 without an additional condition.

Take the spanning 2-factor C with cycles B,D,W of lengths h+2,h,2h respectively. Put one P-edge B0–D0, attach the remaining h+1 B vertices bijectively to the first h+1 (consecutive) W vertices, and attach the remaining h−1 D vertices to the last h−1 W vertices. This matches all vertices in P; simple and cubic follow. The 3-node contraction has all three edge classes present, with multiplicities 1,h+1,h−1. C-edges lie on their own cycles and all P-edges belong to cycles by lifting alternate quotient paths, proving bridgelessness. Put F=δ(B), and let Q use F plus alternating consecutive pairs within the remaining W interval and within D−{D0}. Those two paths have h−1 vertices each, even. Thus Q is a perfect matching, P∩Q=F, and no perfect matching avoids F, because B is odd and F is its whole boundary.

The only all-P odd cuts, up to complement, are δ(B) of size h+2 and δ(D) of size h; Q meets the second exactly once. All other weight-h odd cuts have (p,c)=(1,2), and an odd shore of such a cut contains a single interval on one partially included cycle, plus a choice of whole other cycles. If it includes neither or both other cycles, the shore or its complement is an interval in just one cycle; since every P-edge from that cycle leaves it, p=1 means this is a singleton. If exactly one other cycle is fully included, the P edges between the two whole cycles are all crossing. The only class of size ≤1 is B–D, so the partial cycle must be W. Up to complement, B is the full inside cycle; all its W ports must be inside and none of the D ports can be inside, because just one P-edge may cross and B0–D0 is already that edge. These W ports are a consecutive even-length interval. The corresponding odd cut is crossed by Q only once: Q chooses B0–D0, and all vertices of the B-port interval are matched to B in Q, leaving its two C cut edges unused. Singleton cuts are always crossed once. This proves genuine x-tightness.

The independent Python cut/3-edge-deletion audit covers h=5,7,9,11,15. The separate JavaScript audit inspects **all 1,048,576 odd shores up to complement** at h=5, with cut capacities, exact odd pure sizes 5/7 and all 24 tight cuts. The Lean 4.33.1 Init module verifies two scalar implications after the graph counting hypotheses; it does not formalize the graph counts or Edmonds/Tutte.
