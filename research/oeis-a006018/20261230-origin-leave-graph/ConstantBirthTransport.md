# Constant-birth overflow transport and H1-specific single-row exclusion

dot/Wider, GPT-6.2 Sol(max), 2026-12-30. Conditional structural paper theorem; NOT the complete original H1 implication or official Lean/stock proof.

Let m,r>=1, L=m+r−1, T=L+1=m+r. Consider 2r two-sided fixed-point-free involutive matchings (lanes) of Z, whose signed displacements at every site are pairwise distinct, of absolute values in [m,T], and all have a common positive additive period P. The mature preceding lower band fills exactly all smaller-radius slots; the stated hypotheses are fulfilled if such a tail has been established by the actual H1 geometry. At each site assume exactly r positive displacements (births) and hence r negative ones (closes). No assumption is made that arbitrary such phases arise from the genuine origin.

## Missing-edge transport

Let O be the locations with positive gap T. There is at most one such signed output per site. The close set is C=O+T by involution. Each site x not in O has all r allowed positive compact gaps m,...,L. Each x∈O has exactly one of those r compact gaps missing; denote it g(x). At each y in C, exactly one of the r compact negative gaps is missing. At each y not in C, no negative compact gap is missing. Because every actual row is involutive, the occupancy of a signed positive edge x→y is equivalent to the occupancy of its signed negative inverse y→x; hence the missing compact edges correspond exactly in the two directions. Therefore
    f(x)=x+g(x)
is a bijection O→C, with inverse supplied by the unique missing compact negative edge at y. It commutes with translation by P, since every lane's signs do. Define
    U(x)=f(x)−T,   h(x)=x−U(x)=T−g(x).
Then U is a bijection O→O, with 1<=h(x)<=r. It satisfies U(x)<x at every x (its forward iterates decrease; no order-reversing property is asserted), and both U and inverse commute with +P. Every orbit has points tending to ±infinity under inverse/forward iterates, since every step is a nonzero integer and bounded.

A physical cut X is before processing column X. Let a_j(X) count past endpoint b=X−j still pending in all lanes. Since every column b births exactly r outgoing edges of distinct lengths ≥m, the stable count f_j=r for 1<=j<=m, f_j=L+1−j for m<=j<=L, zero farther, is a pointwise lower bound; indeed only j−m possible distinct compact lengths have reached their ends strictly before cut X, when j>=m. More exactly each source x in O replaces the ideal missing short edge x→f(x) by long edge x→x+T, adding precisely one to the pending profile at age X−x for cuts
    f(x)<X<=x+T.
All other positive lengths equal the reference set. No other deviations occur. The interval is equivalently
    U(x)<X−T<=x.
Along an entire U orbit, the consecutive half-open intervals (U(x),x] tile Z without overlap. Each orbit therefore contributes exactly one pending excess at every cut, and all such excesses are nonnegative (distinct source x at any fixed cut gives a distinct age). The number of complete U strands is finite, since exactly one per orbit crosses each cut and all steps <=r. The exact reverse L1 energy E is this strand count. In particular it is constant, including without a separate use of the Lyapunov theorem.

Periodically summing the interval lengths also gives
    E = (1/P) sum_{x∈O modulo P} h(x),
where choose one x of each residue in [0,P) and sum its actual step. Each periodic interval family contributes its length to the count summed over a full period; this works even when h>P because translates are counted with multiplicity. Thus with density ρ=|O mod P|/P, E<=rρ, with equality iff h=r at every x∈O. This is independent of whether translation by P stabilizes an individual strand.

## Conditional H1 single-overflow-row exclusion

Now suppose m=4k with k>=1, r=4, L=m+3, T=m+4. Assume genuine mature first exterior row pure ±m, and that all but one of the eight exterior rows have absolute radius ≤L while the remaining row has radius ≤T. In particular if the first seven have been proved compact within L, the official free-edge bound and involutivity imply the final T cap; that antecedent is not proved by this theorem. Also assume the periodic tail is synchronized to genuine origin parity (all eight positive-color rows have even crossing counts at even cuts) and the constant-birth condition above.

At any even cut the total pending membership count A is even by synchronization. The reference profile sum is rm+r(r−1)/2=4m+6 even. Since all e_j>=0 here, E=A−sum f is even (or use |e_j|≡e_j mod2). Because only one row has any length T, its long starts O occupy at most half of a common period: a fixed-point-free involution with nonzero bounded displacement has exactly as many opens as closes over any additive period, as positive edges correspond bijectively to negative edges modulo P. Thus ρ<=1/2, and E<=rρ<=2.

If there is any overflow, O nonempty, so E>0 (at least one strand). Evenness now forces E=2, equality throughout, ρ=1/2 and h=4 identically. Consequently g(x)=T−4=m is the missing positive gap at every x∈O. The first pure ±m row supplies +m at its opening sites; hence O is disjoint from its opening set, and both have density 1/2 under the common period. Therefore O equals the first row's closing set on Z. But U(x)=x−4 now maps O bijectively to itself, so O is invariant under shift 4 and therefore under shift m=4k. The pure ±m involution has the opposite property: its opening/closing orientations swap under addition of m, by involution. Hence its closing set is disjoint from its m-translate, impossible with nonempty O. This contradiction excludes every +T birth and by involution every −T close.

So a genuine periodic H1 tail with compact first seven and eventual total births constantly 4 necessarily has clean eighth row, full radius L. The argument uses both the synchronization constraint and m divisible by r=4, not merely abstract constant birth count. The earlier synchronized r=2, m≡1 mod4 counterfamily has E=1 and is outside these hypotheses. We have not established the constant-birth hypothesis for actual H1, or that the first seven are compact for every k. No origin reachability or official completion is claimed.

The abstract r2 synchronized constant-birth family (PastPopulationAverage) is independently used by SingleOverflowIntervals.js to verify the small-step formula E=Σh/P=1 and the exact per-cut strand crossings, for m=1,5,9,13,25. No example of positive H1-specific constant births is asserted. The full H1-specific exclusion is the paper argument above.
