# Mixed Type B: singleton parity-gap and multi-strand sufficient conditions

dot/Wider (GPT-6.2 Sol(max)), 2026-12-30. New conditional mathematical theorem, not merely a finite census. This does not cover every mixed Type B: actual fourth singleton transport may use both odd and even gaps; later sections extend two specific sufficient conditions to arbitrary unions of selected strands, not all multi-live cases. No official stock check.

## Model and first general theorem

Put m=4k≥4, d=m+1, S=m+2 (even), L=S+1. The residual unused involution after the first three exterior rows is F3 with |F3(x)−x| ∈ {m,d}, extended to Z on a common mature period. Assume the fourth long-start set O is **one** bi-infinite strand of T(x)=F3(x+S), with increasing sites a_i (i∈Z). N is the two-neighbour residual successor after the fourth: N(x)=F3(x) if x∈O, otherwise x+S. By inversion and T(a_{i−1})=a_i, for an active vertex a_i this is equivalently N(a_i)=a_{i−1}+S. The fifth transport inverse satisfies U⁻¹(x)=x+1 off the site preceding an a_i, and U⁻¹(a_i−1)=a_{i+1}. Thus the two U-strands are the alternating half-open integer intervals [a_i,a_{i+1}), as proved in the earlier singleton-gap packet.

**Theorem A (pure odd displacement along the singleton strand):** If every T-gap a_{i+1}−a_i is odd, i.e. in {1,2S−1}, then the existence of any U-strand which avoids opposite N² classes forces a_i's gaps to alternate 1,2S−1 forever, up to choosing the starting index. In particular O has period 2S. The claim needs no purity of F3 at vertices away from O+S, and no assumption that the fifth row itself is periodic.

Proof. If a U candidate avoids collision, all of its interval gaps must be short: a gap≥S+2 gives the earlier direct N-neighbour collision. Since 2S−1≥S+2, the chosen index parity has every gap exactly 1. Reindex so that parity is even and put b_i=a_{2i}. Then the candidate D consists of the individual vertices b_i (one-point half-open intervals), and all active sites of O are precisely b_i and b_i+1. Consecutive b gaps are

    b_{i+1}−b_i ∈ {2, 2S}.

All b have one absolute parity ε. Set s=S/2 and t_i=(b_i−ε)/2; this increasing sequence has steps 1 or S=2s. The earlier independence/apart property O∩(O+S)=∅ excludes the case all t steps equal 1, since then b is every integer of one parity and O is all integers.

For any i, let ℓ be the next index after i with b_ℓ≡b_i (mod S), and t the next index after ℓ having that residue. These next visits exist: O is periodic; the even-index b subset is periodic under a suitable doubled period (translation of O permutes its gap indices, and doubling preserves the chosen parity). A further positive multiple preserves residues modulo S.

Starting at candidate point b_{i+1}, N sends it to b_i+1+S because T⁻¹(b_{i+1})=b_i+1. Following N now advances by +S until the first active site in that residue class. Since b_i+1 has the opposite absolute parity to every b, and S is even, the next active site must be b_ℓ+1; no other active sites occur before that by the defining next visit. The number of N steps to reach it is h₁=(b_ℓ−b_i)/S. Then N sends b_ℓ+1 to b_ℓ+S, and again advances +S until the next active site b_t. This takes h₂=(b_t−b_ℓ)/S steps. Consequently

    N^(h₁+h₂)(b_{i+1}) = b_t,

where both endpoints are in D. If these two successive vertical gaps in S-units had opposite parity, their sum would be odd and produce the forbidden opposite N² classes. Equivalently, on every residue modulo s of the scaled sequence t_i, the parity of the successive vertical gaps divided by s must be constant: every two consecutive same-residue gaps have even sum. This counts actual N steps, including both active switches, not merely vertical coordinate distance from the starting b.

Suppose both step types 1 and 2s occur in t. Because the gap sequence is periodic (b uses one index parity of periodic O), both recur cofinally. Choose a residue r modulo s at which a 2s step occurs. That step gives an even vertical gap between consecutive visits to r (the indices are consecutive). Since unit steps recur infinitely, the modular trajectory must also eventually leave r via a unit step, make a complete lap of exactly s unit steps modulo s, and return to r (for s=1, the first unit step itself is the lap). All intervening non-unit steps equal 2s and do not change the residue. From the last visit before leaving to the first return there is thus a consecutive same-residue gap of the form s+2s h, odd in s-units. This contradicts constancy of that residue's gap parities. More explicitly, the residue's sequence contains an even and an odd consecutive gap, so somewhere two adjacent gaps differ in parity, yielding the odd N-path above. We already excluded all unit steps. Therefore all t steps equal 2s, b gaps all equal 2S, and the a-gap sequence alternates 1,2S−1 as claimed.

The all-long t sequence indeed leaves the recognized synthetic possibility in the pure Type A abstract family. The following Type B feature rules it out.

## The second-strand modular coverage obstruction

In Type B, the first pure residual short matching F2 uses displacement ±m, whose sign is antiperiodic at m and periodic at 2m. The second transport T2(x)=F2(x+d) advances either 1 or 2m+1. Every T2 strand visits each residue modulo 2m in order, and T2^[2m](x)=x+Q2 with Q2=2m(m+1). This is the earlier accepted one-hole transport period identity (or direct sum of the 2m jumps, exactly m of each).

Because m=4k and S=m+2:
    Q2 ≡ 4 (mod 2S),     gcd(4,2S)=4,
and every one-step T2 displacement is 1 modulo4. Therefore each whole T2 strand visits every residue modulo 2S: pick one of four consecutive sites to match the desired residue modulo4, then iterate by complete 2m-step laps Q2 to cover all residues in that mod4 class. Since Type B has at least one live second strand, the second matching G2 has a true forward +d move somewhere arbitrarily late in **every** congruence class modulo 2S.

If O4 singleton is alternating 1,2S−1, select an active site a followed by the long gap 2S−1. Then F3(a+S)=T(a)=a+2S−1, hence F3(x)=x+d at x=a+S. This is true at that same residue class for every translation by 2S, because the singleton a_i set has period 2S and T is its next-site map. But G2 has a +d long start in precisely that class, which contradicts the residual F3 being an unused edge after G2. This is a contradiction on the common mature periodic tail, not an origin-prefix argument.

Combining with Theorem A gives:

**Theorem B.** For any genuine or abstract mature Type B with m=4k, if the fourth has exactly one live strand and all its T4 gaps are odd, then both potential fifth transport strands are individually excluded, independently of fifth phase/periodicity. The first-three lower matching model and ordinary one-hole greed/interfaces are still required. No condition on F3's even edges elsewhere is imposed.

## Periodic sufficient condition implying odd gaps

Here is an independent way to check the odd-gap hypothesis using only a period p>0 of the singleton fourth activity O, not the entire F3. If gcd(p,2m) divides m, then Theorem B applies.

Indeed T(x) is the immediate next O site for every x∈O. Because O is invariant under translation by p, this gives T(x+p)=T(x)+p on O, and hence the signed F3 displacement at x+S is the same at all its translations by p. Suppose one such displacement were even ±m. It must coincide with F2 at that site because the earlier first matching already used its complementary ±m edge, leaving F2 as the only distance-m possibility. By the gcd condition choose an integer n such that np≡m (mod 2m); choose it positive and arbitrarily large in its congruence solution class. Then the F2 signed displacement at x+S+np has the opposite sign, by its antiperiodicity. F3 has the unchanged ±m sign there, contradiction. Thus every F3 signed displacement on O+S is odd, and the preceding theorem applies. This argument does not assume gcd(p,d)=1; nor does it require p to be least.

Separately, whenever gcd(p,d)=1, each T2 strand visits all residues modulo p, by the same proof using g=gcd(p,Q2)|2m: choose a T2 site in the desired class modulo g (T2 visits every mod2m class), then add multiples of Q2. If in addition gcd(p,2m)|m, the singleton fourth periodic activity itself cannot exist: even displacements on O+S are already forbidden, and some +d displacement there must occur (all gaps=1 would make O=Z); second live strand would hit that +d class modulo p. This is a stronger contradiction in the doubly-coprime period case but not needed for Theorem B.

## Scope and remaining obstacle

This excludes the entire pure-odd active singleton family in mixed Type B, including the strictly alternating synthetic Type A-shaped obstruction; it is not just a check of finite m. In the remaining mixed cases, some T4 gaps are even (2 or 2S−2) or O has >1 selected strand; the scaled b step reduction need not hold. The full 1,294,608 small-width census and all genuine groups remain separate evidence. Arbitrary a_i gap patterns with even steps can have collision-free U strands if the lower matching conditions are ignored, so a genuine mixed proof must use more than the singleton gap list alone. The new theorem is a paper proof and is not the all-m fifth result, not a registered leaf proof, and not stock verified.

## Companion theorem: all-even singleton gaps are also impossible

Retain Type B, m=4k≥4, S=m+2 even, d=m+1, and singleton fourth O4. Suppose now every T4 gap is even (necessarily 2 or 2S−2). Then all a_i lie in one absolute parity ε. At x∈O4+S, F3(x) has even displacement ±m, so equals F2(x) (the only residual length-m edge after the earlier first matching). At x∈O4 itself the same equality holds: x=T4(a_{i−1})=F3(a_{i−1}+S); involution gives F3(x)=a_{i−1}+S, with even displacement, again the unique F2 edge.

Restrict to the absolute parity ε component and scale r=(x−ε)/2. Put d'=m/2=2k even, S'=S/2=d'+1. The scaled F2' is a pure ±d' involution satisfying the sign antiperiod at d'. The activity O4' is a complete singleton strand of T'(r)=F2'(r+S'): forward and inverse T4 steps on O4 coincide with F2 transport by the equalities above, so their orbits coincide under the scaling. Its independence follows from the original independence of O4 on F3 edges, since on O4, F3=F2. It consequently satisfies the pure-short abstract model of the previously proved Type A nonalternating theorem. That theorem did not require d odd; at even d' the anti sign cannot be perfectly alternating by absolute parity (an even translation would preserve an alternating sign, but the anti translation reverses it). Hence every U' strand of this scaled residual model has an opposite N'^2-class collision.

The physical residual N preserves the entire ε parity component: its off-O4 step +S is even; active steps equal the even ±m F2. On scaling it is precisely the pure model N' (off +S', on F2'). Moreover, each physical candidate U strand is union of alternating intervals [a_i,a_{i+1}); its intersection with the ε component scales to the union of alternating [a_i',a_{i+1}'), which is exactly one U' strand in the scaled pure model by the singleton interval lemma. Every scaled orbit collision lifts directly to a physical N path with the identical odd/even number of N steps. Thus both physical U candidates are individually impossible, without assuming their own periodicity.

This establishes all-even active singleton exclusion, complementary to the all-odd theorem. Any mixed-Type-B singleton counterexample to the general fifth no-skips claim must therefore use **both even and odd** T4 gaps on its unique active strand, not just one even gap. The result is conditional on the singleton assumption; multi-live strands and the mixed-gap singleton case remain open. No additional finite range count is implicated.

## Corollary: two necessary period conditions for a mixed-gap survivor

After the all-even companion theorem, the separate condition gcd(p,d)=1 alone suffices to exclude the fifth candidates, with no assumption on gcd(p,2m). Every live second strand covers all residue classes modulo p because gcd(p,Q2) divides 2m. Both its +d long starts and their +d-translated long closes therefore visit every class modulo p. Since the chosen fourth singleton activity has period p, its next-site map T4 and F3 signed displacement on O4+S are p-equivariant. Any odd gap would be an F3 ±d edge of a fixed sign on one complete congruence class modulo p; a second long start (for +d) or long close (for −d) would conflict in that class. Therefore all gaps are even, and the all-even theorem applies.

Combined with the previous criterion gcd(p,2m)|m, which forces all gaps odd and is excluded by Theorem B, a hypothetical Type B singleton survivor must satisfy, for every positive additive period p of its fourth activity,

    gcd(p,m+1)>1   and   gcd(p,2m) does not divide m.

The second is equivalent to v₂(p)≥v₂(m)+1: odd prime exponents in gcd(p,2m) cannot exceed those of m, so the only possible failure of divisibility into m is the extra factor of two. This is a necessary arithmetic condition, not a proof that actual mixed periods violate it. The actual difficult Type B patterns may share the required odd factor and high two-power.

## Further strengthening: any number of live strands in one absolute parity

The all-even singleton argument extends to an arbitrary independent union O4 of live fourth T4 strands provided the entire active set O4 is contained in a single absolute parity ε. This includes every all-even singleton but is strictly more general. Since T4 maps O4 bijectively onto itself, all its gaps on selected sites are even; hence F3=F2 on O4+S and on O4 exactly as above. Scaling that active parity gives an arbitrary independent union of full strands of the pure distance d'=m/2=2k model. Full-strand and independence assertions follow by the same forward/inverse equality on O4; no singleton assumption is used.

In this generalization the physical U-strands need not have the alternating interval description, so do not use it. Instead N preserves both absolute parities: off O4 it adds the even S, on O4 it equals the even F2. Write S=2s (so s=d'+1) and define the scaled maps by N(2r)=2N_e(r), N(2r+1)=2N_o(r)+1. Since L=2s+1, U=N−L has exact layer formula
    U(2r)=2(N_e(r)−s−1)+1,
    U(2r+1)=2(N_o(r)−s).
Thus U alternates the two physical parities. If ε=0, the other layer contains no selected activity and N_o(r)=r+s, so U² restricted to the active even layer is exactly r↦N_e(r)−(s+1). If ε=1, N_e(r)=r+s, so U² on the active odd layer is likewise r↦N_o(r)−(s+1). This is precisely the pure model's fifth transport at scaled width d', whose short residual is F2' and whose selected fourth activity is the independent union in that layer. Both formulas are equalities of integer displacements, not just congruences.

Every complete physical U-strand meets both absolute parity layers, and its intersection with the active layer is one complete U²-strand under either direction, hence a pure scaled U'-strand. That pure model is nonalternating because its d'=2k is even and its sign is anti at d'. The already proved pure-distance theorem therefore gives two sites in the scaled strand that lie in opposite N'^2 classes of a common N' path. N on the active physical layer is conjugate to N' by the scaling, so the same odd number of N steps joins the two physical sites. These are within the original physical U-strand, giving the forbidden collision.

Thus, for arbitrary m=4k and any number of selected fourth strands, if all their active sites occupy only one absolute parity, every fifth transport strand is excluded. The difficult complementary cases include activity on both absolute parities and any selected T4 strand using both parity types of gap. This is not a proof when even-gap strands are separately contained in opposite parity layers: there the exact U² formula is a composition of two distinct active-layer transports and cannot be replaced by either pure model.

## Further independent criterion: a common pure odd-distance surrogate on active sites

Retain mature mixed Type B lower data, m=4k, d=m+1, S=d+1. Allow any number of selected fourth strands. Suppose there exists a pure distance-d involution F* on Z, with F*(x)=x±d and sign antiperiodic at d, such that F*(y)=F3(y) for every y∈O4+S. This is a condition only on the sites consulted by the selected T4 trajectories; F3 can contain mixed-distance edges elsewhere. Equivalently, every consulted edge is odd length d, and its sign constraints are consistent when reduced modulo 2d with sign reversal after d. One can fill unprescribed residues of a sign independently on 0,…,d−1 and antiperiodically extend. In fact a nonempty all-odd selected orbit visits all residues modulo 2d, since its jumps are 1 or 2d+1 and hence increment 1 mod 2d, so consistency alone decides this condition.

The forward transports T4(x)=F3(x+S) and T*(x)=F*(x+S) coincide on O4. Since T4 maps each selected strand bijectively onto itself, T* also preserves it in both directions, and each is precisely a complete T* strand. For any y∈O4, let x=T4⁻¹(y)∈O4. Then F3(y)=x+S=F*(y) by both involutions and the assumed edge agreement at x+S. Thus the independent-set condition transfers (O4∩F*(O4)=∅) and the entire physical fifth residual N (off O4: +S, on: F3) coincides with the pure surrogate N*. Consequently U coincides exactly as well, not just in projection. These facts hold for an arbitrary union of selected strands.

If F* is not strictly alternating, the earlier proved pure nonalternating theorem excludes every fifth transport strand in this model. If F* is alternating, each T* step is odd (1 or 2d+1) and flips its sign phase, so every two steps advance 2d+2=2S. Every single T* strand and every union are then 2S-periodic. On any selected strand, the sign at successive x+S alternates, so at least one whole congruence class modulo 2S has F*(x+S)=x+S+d. By assumed agreement F3 uses this forward +d edge throughout that class. But nonempty second T2 live strand covers every modulo-2S class as proved above; thus G2 uses the same edge somewhere arbitrarily late, contradiction. Therefore under the common-surrogate condition, all physical U candidates are excluded for **every** number of selected fourth strands.

This criterion is stronger than pure F3 globally and independent from the one-parity scaling theorem. It does not say all-odd gaps alone suffice for multi-live when their signs at two heights/residues cannot be glued to a single d-antiperiodic word. Actual mixed-gap selected trajectories violate its odd-length premise, and these remain outside.

## Portable checked odd-gap recurrence

TypeBOddSingletonKernel.lean separately proves the scaled modular-return contradiction: the next-visit map covers every occurrence of its residue, the two-step parity relation and an initial even long step imply every later visit has the same mod-2s residue, cofinal unit steps realize exactly s units, and the displacement then equals s modulo 2s, contradiction. This is a strict portable Lean 4.33.1 proof of the combinatorial terminal lemma under its displayed interfaces, not a formalized construction of N and the next-visit relation from the full game. Exact SHA256 e073082f55c39611041b580a32f15d5d893dabaa8d5187eef4ab85d5a2dabab4, actual EXIT0 wall 3m12.479s, six audits standard-only or axiom-free; Wider execution. The official Band/no-skips dependency is still not stock-integrated.

Main-dot independent review covered both singleton uniform-gap proofs, the period necessary conditions, and the new arbitrary-union one-parity U² scaling plus the exact compatible pure odd surrogate condition. The cofinal modular-return kernel above was run by the Wider agent. All results are conditional paper proofs with separately labeled native kernel evidence, not full official Lean integration or an original solution.
