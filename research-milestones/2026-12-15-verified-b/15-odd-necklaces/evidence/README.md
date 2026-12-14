# Finite odd orders, shortened proof

See [OEIS](https://oeis.org/A006946), Lichiardopol, Prop. 4.3(b), and the current @rich2600 proof in live-baseline. The orbit count and use of complementary starts are related to the incumbent; this is a change of proof architecture and length, not a novel mathematical upper bound.

Let q=2m+1 be one of 3,5,…,17. R rotates a binary word left, f is the 0/1 indicator of the independent set, W(x) sums f over q rotations counted with multiplicity, P_d is the indicator of R^d x=x. Take (a,b)=(2,0) for q=9, (4,2) for q=15, (0,0) otherwise. Then

    2W(x)+1+a P_3(x)+b P_5(x) ≤ q+(q+1+a+b) P_1(x).

A nonconstant word has no consecutive selected rotations on its tour; the active shorter periods 3 and 5 cost an additional loss for repeated odd cycles, and their simultaneous occurrence forces period 1. There are at least 8 or 32 words when the corresponding shorter correction applies, witnessed by repetition. Sum by rotation invariance. The resulting bound is exactly one above the target. Equality would saturate every inequality, including both constants.

To refute equality take two short complementary ladders with digits c=0 and 1, w_i=c^(q−2i)(c !c)^i for 0≤i≤m. On each nonconstant ladder tour every edge alternates except a single 00 edge. Between zeros separated by an even positive distance <q, that exceptional edge cannot lie in the arc, so both inward neighbors are selected. Starting at each selected constant, inductively the rotations of w_i at offsets 1 and 2(m−i)+1 are selected. Their two overlaps force zeros in the next tour at offsets 0 and 2(m−i); the even arc pushes the induction. The two last selected rotations for opposite starts are distinct shift neighbors, a contradiction.

The compiled Init-only block covers the combinatorial argument and all small certificates, not the final conversion to the official Mathlib structures. No lower bound or infinite tail follows.
