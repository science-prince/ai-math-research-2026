# Independent transversals at width 2d: all cactus interaction graphs

This paper-stage theorem is a separate addendum, not a solution of the full [Left to Solve conjecture](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree). It uses the already-frozen two/three-part weighted path-suppression checkpoint, not the narrower tree/unicyclic-skeleton flower classification. No official write, reduction or verifier run was made.

## Theorem and normalization

A cactus here is a finite simple graph in which each edge belongs to at most one simple cycle. Consider arbitrary interpart conflict weights in [0,1] on parts of size 2d, with weighted degree at most d at every vertex and d>=1. Suppose the interaction graph of parts is a cactus (one may also place the weights on a cactus template and allow some template arms to vanish). Then the weighted transversal count is at least 2d^n. In fact, each nonempty connected component contributes a normalized factor at least 2; a connected component containing at least two blocks contributes at least 9/4.

As before, an integral over a part means d^{-1} times the sum, giving each part measure 2 and every normalized weighted degree at most 1. A normalized count is the integral of the product of all compatibilities 1-w and hence the ordinary weighted count divided by d^(number of integrated parts). In a rooted message the root choice is fixed and is not one of the integrated variables. An arm degree is the integral over the opposite part's choices, whether or not weighted choices matter elsewhere. The argument uses arbitrary real weights throughout; integer and fractional weights are not rounded.

## Block incidence tree and induction invariant

In a connected cactus, a non-cycle edge is a bridge (otherwise its endpoints have an alternate path). Different cycles share no edge and at most one vertex: if two edge-disjoint cycles share at least two vertices, choose an arc of the second cycle between consecutive common vertices. Its interior avoids the first cycle. Joining the arc to either of the two arcs in the first cycle makes two cycles sharing that arc, contradiction. Make each cycle a block, and each bridge its own two-vertex block. The incidence graph on all original vertices and these blocks is connected, since every original edge lies in a block. Deleting one edge of each original cycle keeps the original graph connected (the rest of that cycle still joins the endpoints, since cycles have disjoint edges) and leaves no cycle. Thus the original graph on n parts has n-1+#cycles edges. An edge block contributes one more incidence than its number of original edges, while a cycle block contributes exactly as many, so the connected incidence graph has n+#blocks-1 edges and is a tree. The isolated one-vertex component is allowed.

Root this incidence tree at a part vertex. A **single block-branch** at a part P consists of a single child block and its descendant blocks and part vertices; there are no other contacts with the rest of the cactus except P. At every fixed choice x in P write s(x) for its degree spent on that branch. Only the one child block contributes to this degree at P. Put c=3/4. The invariant is the pointwise lower bound
$$
\text{normalized completion of the single block-branch rooted at }x\ \ge\ c(2-s(x)).\tag{I}
$$
Induct on the number of blocks. Distinct child block-branches at any part v are conditionally independent given its choice, since they meet only at v and have no arms between them. If v has k>=1 child blocks and degree spends s_i, with S=sum_i s_i<=1, the inductive product is at least
$$
c^k\prod_i(2-s_i)\ge c^k2^{k-1}(2-S)=c(2c)^{k-1}(2-S).
\tag{A}
$$
Here the elementary inequality product_i(1-u_i)>=1-sum_i u_i for u_i in [0,1] follows by induction, and applies with u_i=s_i/2. Thus this product is always at least c, including arbitrary numbers of child blocks; if k=0 the exact empty product 1 is also at least c. If v is in a parent cycle and spends t on its two cycle arms, S+t<=1 implies the stronger lower bound c(1+t) whenever k>=1. We call this v **marked** if k>=1 and use just this lower bound; unmarked v have no descendant blocks and weight 1.

## Bridge and bare rooted cycle

For a bridge child block at P, write Q for its other part. For each choice in Q the descendant completion is pointwise at least c by (A), or exactly 1 if no descendants. Therefore after choosing x in P, Q and its descendants contribute at least c integral_Q(1-w(x,y))=c(2-s(x)). This gives (I) even if the branch consists of the bridge alone.

Consider now a cycle child block of length m>=3 rooted at fixed x in P. Along the surviving path of m-1 other parts let a<=b be the root x's degrees to its endpoints, and let s=a+b. Starting at the more blocked endpoint gives a first-choice weight 2-b. In the unmarked path, intermediate steps contribute at least 1, and the last step contributes at least 1-a because it may lose at most 1 to its preceding choice and at most a to x. These numbers multiply: at each step the uniform lower bound on its subsequent continuation can be taken outside the preceding nonnegative weighted sum. Hence a bare rooted cycle contributes at least
$$
(2-b)(1-a)\ge f(s)=(2-s/2)(1-s/2)\ge c(2-s).
\tag{B}
$$
For the middle inequality use b=s-a and minimize (2-s+a)(1-a) over 0<=a<=s/2, where it is decreasing. The last difference equals (1-s)(2-s)/4 >=0. This handles no marked nonroot parts.

## Rooted cycle with at least two marks, or a single interior mark

Use the same orientation starting at the more blocked endpoint. At an ordinary nonterminal path position, fix its choice y and let r be its degree toward the next part. If marked, its own descendant factor is at least c(1+t(y)) >= c(1+r), and its local next-step integral is 2-r. Their product is at least 2c since (1+r)(2-r)=2+r-r^2>=2. If unmarked, the product is at least 1. This pointwise compensation binds the current choice's descendant factor to the **outgoing** conditional integral; there is no use of an unconditioned average child weight.

One must also handle the **penultimate** position differently because the terminal choice already conflicts with the fixed root. Its next-step integral, before the terminal's own descendant weight, is at least 2-a-r by the union bound. If the penultimate position is marked, then
$$
c(1+r)(2-a-r)\ge 2c(1-a),\qquad
(1+r)(2-a-r)-2(1-a)=(a+r)(1-r)\ge0.
$$
If unmarked one simply keeps 1-a. At the terminal position the own descendant factor is at least c if marked, else 1. Backward induction from that terminal through the path now proves a uniform lower bound with a factor 2c for each nonterminal mark, and c for a terminal mark, times the bare lower bound (2-b)(1-a). The first part's own factor is included in its appropriate transition; the root conflict into it gives the front factor 2-b. If the path has exactly two vertices, its first position is the penultimate one, so no special exception is needed.

With at least two marks the total multiplier is at least c(2c)=9/8 (even if one is terminal). With a single interior mark, neither terminal is that mark, so the multiplier is 2c. In either case (B) proves (I). “Interior mark” here means a marked part not cycle-adjacent to the root, not an arbitrary interior of the whole incidence tree.

## Sole mark adjacent to the root, long cycle

When m>=4 and U is the only marked nonroot part and is adjacent to P, the other P--U arc traverses m-2 consecutive unmarked degree-two internal parts. They have no descendant blocks or extra contacts in this branch. Apply the frozen distinct-endpoint **path-suppression theorem** (blocks of two or three, allowing zero output arms) to that arc, retaining the original direct P,U arm. This is a pointwise conditional comparison for every fixed pair x in P,u in U: the original normalized completion factor through the long arc, multiplied by the direct-arm compatibility, is at least the new effective P,U compatibility. At x the new degree into U is at most the old direct-arm degree plus the degree released at the first internal neighbor along the long arc, i.e. at most s(x). Termwise comparisons continue to hold in case a shortened arm vanishes: subsequent internal leaves can be summed at a pointwise cost of at least 1 each, and zero arms add no degree. Thus, with the marked descendant factor G_U(u)>=c,
$$
\text{branch completion at }x\ge \int_U G_U(u)(1-w'(x,u))\ge c(2-s(x)).
$$
Nothing was asserted about replacing a same-endpoint path; the boundaries here really are two distinct parts. A pre-existing direct P,U arm is permitted by the frozen replacement rule.

## Sole mark in a triangle

Let U be the one marked nonroot part and V the unmarked one. With x fixed, set A(u)=1-w(x,u), B(v)=1-w(x,v), alpha=integral_U w(x,u), beta=integral_V w(x,v), and R=integral_V B=2-beta>=1. Then s=alpha+beta<=1. For m(u,v)=w(u,v) put k(u)=integral_V m(u,v), q(u)=integral_V B(v)m(u,v). The degree cap and 0<=B<=1 imply 0<=q<=k<=1. The marked rooted factor at u is at least c(1+t(u))>=c(1+k(u)), using only the U,V contribution to its two cycle arms. Thus
$$
\begin{aligned}
\text{branch completion}/c
&\ge\int_U A(u)(1+k(u))(R-q(u))\
&\ge\int_U A(u)(1+q(u))(R-q(u))\
&\ge (2-\alpha)R-\beta\int_U A(u)q(u).
\end{aligned}
$$
The first substitution is safe because R-q>=0. The last inequality uses (1+q)(R-q)-(R-beta q)=q(1-q) >=0 since beta=2-R. Fubini and V's degree cap give
$$
\int_U A q=\int_V B(v)\int_U A(u)m(u,v)\le\int_V B(v)=R.
$$
Consequently the branch completion divided by c is at least (2-alpha-beta)R>=2-s since R>=1. This proves (I) without any regularity, integrality, orientation, or equal-degree assumption. Together with the previous cases it closes the block induction.

## Integrate the root, with all edge cases

If the connected cactus has at least two blocks, choose a part P incident with at least two blocks. Such a part occurs along the path between block vertices in the incidence tree. Let r>=2 be its child block count in that rooting. There is no parent arm; the sum of its spends over the branches is at most 1 for each root choice. Formula (A) and integration over the root part (measure 2) give normalized count at least
$$
2c(2c)^{r-1}\ge 2c(2c)=9/4.
$$
An isolated part gives exactly 2. A single bridge gives at least 2 by conditioning on either root part and using its opposite-part compatibility integral at least 1. A single bare cycle gives at least 2 by the two-endpoint slack proof: delete one part P; the extension through it is at least (1-a(x))+(1-b(y)) for the two remaining path endpoints. With either endpoint fixed the remaining path has normalized count >=1, so summing both slack terms separately gives >=4 minus the two incident arm masses at P, hence >=2 by P's degree cap. This includes a three-part bare triangle; no use of the weaker rooted bound is needed for this base case.

Distinct components multiply, since there are no constraints between them. This proves the stated cactus theorem. The all-cactus theorem does not extend the root-branch invariant to arbitrary noncactus cores or solve the general counting conjecture. The reliance on the frozen path theorem is explicit; no official OMA target was checked.

See VERIFICATION.txt for the exact weighted branch tests and the scope of local Lean arithmetic. The weighted graph assembly and this block induction are paper proofs.
