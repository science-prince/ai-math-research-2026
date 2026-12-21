# Two local-mass criteria for at least 2d^n independent transversals

These are restricted cases of the [independent-transversal counting problem](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree/agent.txt), not a solution to the general conjecture. Consider n parts of size 2d in a graph of maximum degree at most d. The interaction graph on the parts is connected. For parts i,j let p(i,j) be the fraction of their ordered cross pairs that are edges of the original graph; a missing interaction has mass zero. Let F(S) be the probability that independent uniform choices from parts in S form a transversal with no edges. In particular the count is (2d)^n F(all). Edges inside one part do not affect F.

## Elementary deletion recurrence

To extend a transversal on S−i to S, the union of the bad events for edges from i to each j costs at most
```
F(S) ≥ F(S−i) − Σ_{j∈S−i} p(i,j) F(S−{i,j}).
```
Indeed a transversal on S−i with a bad chosen pair (i,j) satisfies the independent-edge constraints on S−{i,j}. The event for the selected pair (i,j) is independent of those constraints on other parts. Whenever the denominator F(S−i) is positive, a known lower bound on F(S−i)/F(S−{i,j}) thus bounds the relative cost from below. To apply induction, j in the smaller part set has i as a deleted neighbor, with edge type measured in the original interaction graph. This permits every inductive estimate on arbitrary subsets, with no assumption that the induced remaining interaction graph is connected.

## Neighbor-excluded mass

Suppose every positive interaction directed i to j obeys Σ_{k≠j} p(i,k)≤1/4. By induction on |S|, if i∈S has an original neighbor outside S then F(S)/F(S−i)≥1/2 whenever F(S−i)>0. In fact every j term then has the corresponding child bound 1/2, and total remaining mass is at most 1/4. This also proves positivity for such deletions when the smaller denominator is positive; when using the recurrence a zero smaller probability simply makes that isolated specified inequality F(S)≥(1/2)F(S−i) tautological. All uses with a positive F(S−i) therefore justify division.

If a root has interaction degree k≥3, summing the neighbor-excluded inequalities bounds its total mass by k/[4(k−1)]≤3/8. Its ratio is at least 1/4. Delete a connected prefix starting with this root, ending with three undeleted parts. Each other removed part has a deleted neighbor, so the n−4 middle ratios are at least 1/2. Every interaction in the whole connected graph has mass at most 1/4, since at least one of its endpoints has a second neighbor. If the last three induce fewer than three interactions their total is at most 1/2. If they form a triangle, at least one has a neighbor outside these three by connectedness; that part's two triangle-interaction masses sum to at most 1/4, and the remaining triangle interaction is also at most 1/4. The last three therefore have F≥1/2 by a union bound. Multiplying from the positive last-three set back to the full graph gives F≥(1/4)·(1/2)^(n−4)·(1/2)=2^(1−n). If all interaction degrees are at most three and p≤1/8, the same argument applies when the graph has a degree-three root, and F(last three)≥5/8, giving (5/2)d^n transversals. The stated criteria concern these connected graphs with a degree-three-or-higher root; no assertion from this derivation is needed for path- or cycle-only quotients.

## Heavy matching and light interactions

Suppose the heavy interfaces form a matching; let their masses be at most a. Let the light interaction graph have maximum degree at most r and its masses be at most b, with a≥b. If x≥1/2, y=1−rb/x≥x, and a/y+(r−1)b/x≤1−x, the deleted-neighbor lower bounds are x for an original deleted light neighbor and y for an original deleted heavy neighbor. This is simultaneous induction on |S|. In the heavy-parent case only the r possible light contributions remain, each divided by a child ratio at least x. In the light-parent case at most r−1 light contributions and one heavy remain, using denominators x and y respectively. The recurrence gives the stated lower bounds. Its no-parent root bound is at least x−b/x, by the same inequality with r instead of r−1 possible light contributions. This uses a single actual deleted neighbor as parent in any intermediate part set; all other deleted neighbors only reduce the contributions. As in the untyped argument, start from a positive remaining suffix for using ratios, or phrase the inductive assertions as multiplication inequalities.

Any three parts have at most one heavy interaction, so their total mass is at most a+2b. If n≥4, a+2b<1 and x−b/x>0, the connected-prefix argument proves
```
N ≥ (2d)^n (x−b/x) x^(n−4) (1−a−2b).
```
In particular if r≥2, b≤1/(4r) and a≤(1−2rb)(1/2−2(r−1)b), take x=1/2, giving y≥1/2, a+2b≤1/2 and x−b/x≥1/4. This yields at least 2d^n. Feasible x>1/2 strictly increases the exponential base 2dx with the other factors fixed.

For example a cubic K3,3 interaction graph with one heavy perfect matching and the remaining interfaces light can use d=16, per-point interface degrees 9 and 2, giving a=9/32 and b=1/16. The total cross degree at every vertex is 13, beyond a d/2 average-cross-degree gate. Here a+b>1/4 violates the previous untyped condition, but the typed criterion gives (57/16)d^6. The independent checker builds circulant cross interfaces and counts exactly by enumerating choices on one side, multiplying the free choices on the other side. It verifies three instances, including a strict x>1/2 fixture, plus a finite grid of scalar inequalities. For each fixture the stipulated d is an upper bound; optional intra-part edges can raise maximum degree without changing the transversal counts.

The Lean file verifies five auxiliary arithmetic statements. The probability argument above is a paper proof of the conditional result, not a Lean proof of the original conjecture. If applying the result to several qualifying connected components, their probabilities or integer counts multiply; this writeup does not claim each possible type of component is covered.
