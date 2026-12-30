# A369713: complete two-exception formula and weighted polynomial contribution

**Scope.** Paper theorem for ALL multiplicative multisets of the form W={w,v}⊔{a repeated s times}, with a,w,v integers ≥2, w≠a and v≠a, w=v allowed, s≥0. Not the original unrestricted conjecture, not stock Lean. It extends the preceding TwoMarkerFibonacci and SingleExceptional results. The critical new case is both exceptional values powers of a; it is not a marked-poset isomorphism and needs the distinct-numerical-partition argument below. Prior attribution and official preflight remain as in those packets (Mirzavaziri–Yaqubi, arXiv:2611.18194v1; official R1/R2/R3 and open #326812).

Let d=|log_a(w/v)| if w/v is an integer power of a (possibly a^0 or negative power), otherwise d=−1. Let Fib_0=0, Fib_1=1, Fib_(j+2)=Fib_(j+1)+Fib_j. Write μ(W)=μ(W,{prod W}) in the exact distinct-numerical-multiset coarsening poset.

**Theorem.** If d=−1, μ(W)=(-1)^(s+1)(s+1). If d=0,
    μ(W) = −(2 Fib_(j+1)−1) for s=2j; Fib_(j+3)−1 for s=2j+1.
If d≥1, put r=s−d−3. Then
    μ(W) = (-1)^(s+1)[s+1 + Σ_{0≤j≤floor(r/2)} (r−2j+1)Fib_(j+1)],
with empty sum for r<0. Thus every such interval satisfies sign alternation, including arbitrarily colliding exceptional factors; magnitude and sign depend solely on s and the relative power-gap d, not on a,w,v separately.

## 1. Nontrivial cosets: exact separated upper recurrence

Work in the abelian quotient group of positive rational numbers Q_{>0}/a^Z. Its trivial class consists among integers ≥2 exactly of a^j, integers j≥1, since a>1. If exactly one of w,v is trivial, the other is ratio-isolated: products of all remaining factors are powers of a, so their ratios cannot equal the nontrivial factor. The earlier ratio-isolated theorem gives (-1)^(s+1)(s+1), since the remaining factors are one distinct exceptional value and s copies of a; this is the d=−1 case.

Suppose both classes of w,v are nontrivial. Every occurrence-level grouping of W is either separated (the two exceptional occurrences belong to different blocks) or merged (same block). Separated numerical states have exactly two factors of nontrivial coset, the products wa^i and va^j with i,j≥0; all other factors are a^t,t≥1. Merged numerical states contain at most one nontrivial factor, the product wva^i (it can have trivial class), and all others are a^t. Therefore these two types are disjoint and recognizable from the numerical multiset, independently of the chosen grouping. This remains true when the two classes are equal of order two, or different but inverse, so [wv]=1: all merged factors are then ordinary powers. If [wv] is nontrivial it cannot equal either [w] or [v], because that would force the other class trivial. For the proof only the distinction of at most one vs exactly two nontrivial factors is required.

For any separated state Y, its merged upper coarsenings are exactly the principal ideal of C(Y) obtained by multiplying its two nontrivial factors. Indeed a realizing grouping of Y's occurrences yielding a merged state must put those two factors together (otherwise there would still be two nontrivial factors), so it can first perform that merge, and conversely. The exact recurrence at Y and C(Y) gives
    Σ_{separated Z≥Y} μ(Z)=0 if Y has at least one ordinary factor;
    Σ_{separated Z≥Y} μ(Z)=−1 if Y has no ordinary factors.
For the first line both Y and C(Y) are proper (still at least two factors for C(Y)); subtract their zero upper sums. For the second Y is a two-factor coatom and is the only separated upper coarsening. Hence all separated μ-values are uniquely determined by the separated subposet and whether a state has zero ordinary factors: induction down in number of factors computes each from the already determined strict separated coarsenings. The numerical values of merged states individually need not match any comparison model.

If [w]≠[v], the two nontrivial factors in every separated state are uniquely identified by their distinct cosets. Map wa^i↦q p^i, va^j↦r p^j, a^t↦p^t, for distinct formal primes p,q,r. Exponents i,j are unique as powers of a are injective; any separated grouping of W corresponds to the identical assignment of ordinary a occurrences as exponent units in the model, and vice versa. For a pair of separated states, further grouping cannot combine the two nontrivial factors (or it leaves the separated set). Grouping ordinary factors adds exponents; absorption into either nontrivial factor also adds exponents and preserves its class. Thus the map preserves and reflects the order, with an inverse obtained by the reverse substitutions. It preserves the ordinary factor count. The restricted recurrence is identical to that in the model. At the original state q,r,p^s the ratio-isolated theorem gives (-1)^(s+1)(s+1), using q as marker. This proves the formula even when wv is an ordinary power (e.g. a=6,w=2,v=3), and whenever the cosets differ.

If [w]=[v]≠1, interchange w and v if necessary so w≤v and v=w a^d, d≥0. Then every nontrivial separated factor has unique form wa^t,t≥0, and numerical equalities are exactly equality of t. Map all such factors to q p^t, and ordinary a^t to p^t. As above groupings staying separated correspond in both directions: they never combine the two nontrivial factors, but may absorb ordinary factors into either; the only ambiguity is swapping numerically identical factors and is preserved by the bijection. The model has two q-markers of initial exponents 0,d and s ordinary p singletons. This is an isomorphism of the separated numerical subposets, preserving no-ordinary boundaries, EVEN if the full merged subposet is different. Restricted-recurrence uniqueness now transfers the exact previously proved TwoMarkerFibonacci formula for gap d.

These cases exhaust all except both exceptional factors having trivial coset. In that case w=a^u,v=a^v with exponents renamed 2≤u≤v (the lower bound from w,v≠a); d=v−u. The next proof directly handles that case, where no marker can be recognized by coset.

## 2. Integer partition threshold sums: entirely unmarked pure-power case

For fixed total exponent n, write all numerical coarsenings of a^n as integer partitions of n (powers of a are injective, multiplication adds exponents). Not all factorizations of composite a^n are powers of a, but above any given partition of a-powers every coarsening still consists of a-powers. Thus its exact upper interval and μ are exactly the integer-partition coarsening interval; extra numerical factorizations outside that interval have no effect. Every statement in this section sums only over integer partitions, equivalently distinct multisets of positive exponents. All upper sums are 0 unless the generating state is top, in which case 1.

Let E(t) be the set of partitions whose maximum≥t. Let P(u,v), for 2≤u≤v, mean largest part≥v and second-largest part≥u; in particular two distinct occurrences are required, although their values may be equal. Let Bset(u,v)=P(u,v) with additionally third-largest part≥2. Denote signed μ-sums over these sets by A(t), T(u,v), F(u,v). The event E(t) is precisely the principal upper ideal of (t,1^(n−t)) for t≤n: put the part t in a qualifying output block and distribute all singleton occurrences to fill the residual exponents. Thus A(t)=δ_(n=t) (for t≥2; if t>n the set is empty).

The upper ideal of (u,v,1^(n−u−v)) is P(u,v)∪E(u+v) when n≥u+v. Indeed the special occurrences either stay in distinct blocks, in which case the sorted largest two parts suffice to host them (if any feasible assignment exists, sorting the two target capacities and the two positive requirements maintains feasibility), or they combine in a single block, requiring its size≥u+v. Conversely either condition gives a placement of the special occurrences and the remaining singleton occurrences fill all capacities. These are conditions on the actual output numerical partition, not counts of assignments. Their intersection is P(u,u+v). The source is proper even when n=u+v. Hence for all n (including n<u+v, where both T terms and δ vanish),
    T(u,v)−T(u,u+v)=−δ_(n=u+v).                    (1)
In particular if n=u+v or u+v+1, use u≥2 to get T respectively −1 or 0, since P(u,u+v) then would need total≥2u+v>n.

Fix n≥u+v+2. Consider the source (2,u,v,1^(n−u−v−2)), where the three special occurrences are distinct as occurrences even when some exponents equal. Let I be the proper upper ideal generated by (2,u+v,1^(n−u−v−2)), exactly P(2,u+v)∪E(u+v+2), by the previous two-special argument. I is contained in the full upper ideal of the three-special source, since one may merge u,v first. Both sources proper, so the signed μ-sum over their set difference is zero.

Let sorted threshold pairs
    A1=sort(u+2,v)=(a1,b1),
    A2=(u,v+2)=(a2,b2),
    J=(max(a1,a2),max(b1,b2))=(j,k).
All their smaller thresholds are ≥2, their larger thresholds ≤u+v, and a2=u; a1≥u, so j=a1. The full upper ideal outside I equals
    (Bset(u,v) ∪ P(A1) ∪ P(A2)) \ I.             (2)
To prove equality, choose any realizing grouping. If u and v are in the same block, the output lies in I. Otherwise special 2 either goes to a third separate block, or is merged with u, or with v. These give Bset(u,v), P(A1), P(A2), respectively. Conversely in each event, place special occurrences in two or three distinct blocks with sorted capacities at least the sorted special requirements. For three blocks the requirements sorted are 2,u,v, so the largest three suffice; for pair events use the two requirements shown. Distribute remaining ones freely. Thus each partition in this union is a valid coarsening, including when different special groupings produce the same partition. The subtraction by I and unions are literal set operations, so double counts never arise.

For any pair (c,d) among (u,v),A1,A2,J (2≤c≤d≤u+v), one has
    P(c,d)∩I=P(c,u+v),
    Bset(c,d)∩I=Bset(c,u+v).
Indeed the intersection with P(2,u+v) forces the largest threshold up to u+v and leaves the second threshold c (and third threshold 2 for Bset). The intersection with E(u+v+2) is contained in that intersection, because c≥2. Moreover ordinary intersections without I give P(A1)∩P(A2)=P(J), and Bset(u,v)∩P(A_i)=Bset(A_i), triple intersection Bset(J). These follow by coordinatewise max of thresholds, as A_i dominates (u,v) in each coordinate. They remain exact if A1=A2. Apply inclusion-exclusion to (2), after each set is reduced by I:
    F(u,v)−F(u,u+v)
      = [F(A1)−F(a1,u+v)] + [F(A2)−F(a2,u+v)] − [F(J)−F(j,u+v)]
        −[T(A1)−T(a1,u+v)] −[T(A2)−T(a2,u+v)] + [T(J)−T(j,u+v)].
Because a2=u and j=a1, all supplementary F terms cancel and the supplementary T terms reduce to +T(u,u+v). Therefore with G(u,v)=F(u,v)−T(u,v), using (1),
    G(u,v) = G(A1)+G(A2)−G(J) + δ_(n=u+v).        (3)
This also holds at n=u+v and n=u+v+1: F(u,v)=0 (third part≥2 impossible), T equals −1 or 0 from (1), and all shifted pairs require total≥u+v+2, so their G vanish. For n<u+v both sides zero. Thus no exceptional residual boundary is omitted.

## 3. Normalized recurrence and exact extraction of μ

Let s=n−u−v, d=v−u. For A1 and A2 the normalized residual is s−2 and gaps |d−2| and d+2; for J, the residual and gap are s−4,d if d≥2; s−3,2 if d=1; and s−2,2 if d=0 (indeed A1=A2=J). Induct on s starting from negative residual zero. Equation (3) depends only on d,s, not on u, and each RHS G has strictly smaller s. Hence write G_d(s). Precisely,
    G_0(s)=G_2(s−2)+δ_(s=0);
    G_1(s)=G_1(s−2)+G_3(s−2)−G_2(s−3)+δ_(s=0);
    G_d(s)=G_(d−2)(s−2)+G_(d+2)(s−2)−G_d(s−4)+δ_(s=0), d≥2.
The earlier DoubleMarkerFibonacci paper proved the identical recurrence for J_d(s)=B_d(s)+δ_(s=0), where B_d denotes its signed sum over ordinary partitions of two distinct q-containing factors with an ordinary part≥2. To check, add δ_(s=0) to its Eq. III and use its pure threshold function T_q(s)=−δ_(s=0) on every shifted term. Both recurrences have zero negative residual and are unique by induction on s, simultaneously for all d. Consequently G_d(s)=J_d(s).

By definition −G(u,v)=T(u,v)−F(u,v) sums over partitions with the largest two meeting thresholds and all remaining parts below 2, i.e. all remaining exponents 1. To isolate exactly the top pair u=v, subtract the threshold (u,u+1); for u<v use the two-coordinate finite difference of thresholds (u,v),(u+1,v),(u,v+1),(u+1,v+1), all sorted since u<v. At fixed total n, the exact μ of (u,v,1^s) is thus
    −G_0(s)+G_1(s−1)                              if d=0;
    −G_d(s)+G_(d−1)(s−1)+G_(d+1)(s−1)−G_d(s−2)   if d≥1.
These are exactly the previous q-marker μ extractions after replacing J=B+δ. Therefore the final Fibonacci formulas from the earlier paper apply for every 2≤u≤v and s≥0. This does not assert a poset isomorphism in the pure-power case; the explicit upper-ideal sum derivation is required.

For clarity the rational series for J_d=Σ_s J_d(s)z^s were derived from these recurrences in the earlier proof; equivalently let C=1/(1−z²)^2, D=1−z²−z⁴. Then
    J_(d+2)=C+z²(J_d−C), d≥0,
    J_0=1/[(1−z²)(1−z⁴)],
    D J_1=(1−z−z⁴)J_0+z.
The first identity follows by iterating the difference H_d−z²H_(d−2)=z²(H_(d+2)−z²H_d) for H=J−C: divisibility by arbitrarily high powers implies zero in formal series. The boundary equations give the other two. Thus U_0(z)=−J0+zJ1 = (−2+2z+z³)/D + 1/(1+z). For d≥1, U_d(z)=−(1+z²)J_d+z(J_(d−1)+J_(d+1)) = −1/(1+z)^2 + (-1)^d z^(d+3)/[(1+z)^2 D], as derived algebraically in the earlier paper §7. Coefficient extraction gives the theorem explicitly including s=0,1. This cross-references only a separately proved formal-series identity, not a numerical pattern.

## 4. A weighted ordered-factorization bound for the combined proven classes

Write L(W)=number of distinct orders of all factor occurrences, k=|W|. Set c=3/2, q=2/3. All of the proven classes (ratio-isolated, one exceptional, two exceptional) satisfy |μ(W)|≤c^k L(W). The first two already satisfy the stronger |μ|≤L by their exact formulas. For the two-exception class, sign alternation means Gabs_d(z)=−U_d(−z), with nonnegative coefficients. If d=−1 it is 1/(1−z)^2; if d=0 it is (2+2z+z³)/(1−z²−z⁴)−1/(1−z); and if d≥1 it is
    1/(1−z)^2 + z^(d+3)/[(1−z)^2(1−z²−z⁴)].
At q=2/3 all converge (1−q²−q⁴=29/81>0). Their values are respectively 9, 207/29, and ≤9(1+(16/81)/(29/81))=405/29<14. Hence each nonnegative coefficient has |μ(W)| q^s<14, or |μ|≤14 c^s. For s≥3, k=s+2 and L(W)≥(s+2)(s+1)/2≥10 (w=v is the smaller-order case); c² L≥22.5>14. For s=0 the magnitude is 1; for s=1 it is 1 if d=0, 2 otherwise; for s=2 it is 1 if d=0, 3 otherwise; each is at most c^(s+2)L. This proves the extension.

Take the union of all three proven classes as a set of numerical multisets, so overlapping descriptions and multiple choices of repeated factor never duplicate an element. The total absolute contribution is bounded by the sum of c^|W| L(W) over that set, hence by the weighted ordered-factorization function
    H_c(n)=Σ_{ordered factorizations of n} c^(length), H_c(1)=1.
Splitting off one factor≥2 gives H_c(n)=c Σ_{d|n,d<n} H_c(d) for n>1. By inductive comparison H_c(n)≤n²: indeed
    Σ_{j≥2}1/j² ≤ 1/4+1/9+1/16+1/25+∫_5^∞ x^(−2)dx
                  = 1/4+1/9+1/16+1/25+1/5
                  = 2389/3600 < 2/3,
where the tail integral bound follows from the decreasing integrand on each [j−1,j], j≥6. Thus c Σ_{j≥2} j^(−2)<1, and Σ_{d proper} c d² ≤ c n² Σ_{j≥2} j^(−2) < n². This proves a uniform n² bound for the union of these three classes, not the full A369713 bound. A general proof of |μ(W)|≤(3/2)^|W| L(W) would solve the original, but no such general theorem is claimed here.

## 5. Verification
Independent Python pair-merge and JavaScript occurrence-grouping recursive numerical multiset engines were run for the two-exception formula, all q-coset cases including order-2 and inverse cosets, pure powers of composite bases, and the weighted pointwise inequality. They separately reconstruct integer partitions for n=4..22 and compute exact T,F,G directly from recursive numerical Möbius sums, checking (1) and (3) for every 2≤u≤v,u+v≤n. Exact output is kept in the separate log. No computational formula is used to generate the μ being compared, and none of these finite tests substitutes for the paper proof.
