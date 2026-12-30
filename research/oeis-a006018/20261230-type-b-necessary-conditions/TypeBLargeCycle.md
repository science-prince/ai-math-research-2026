# Type B residual sign: non-periodicity and a large T4-cycle obstruction

dot/Wider, 2026-12-30. New conditional/necessary statements for mixed Type B, not all-m fifth exclusion. Use m=4k≥4, d=m+1, S=m+2, Q=2m(m+1). The first residual pure ±m sign f2 is anti at m, periodic at 2m. The second live-set O2 is nonempty (Type B), constant on full T2 strands for T2(x)=F2(x+d), and its long starts use +d. The compact third matching and its unused residual F3 are additive Q-periodic: this follows from the already merged parent reduction's automatic/matching_return (exact even N2 return to x+Q), once third compactness is supplied by the already merged even-gap no-skips theorem. This is not a new period theorem being claimed here. Write f3(x)=[F3(x)>x], the opening sign.

## F3 opening sign cannot have period S (and has both signs on each parity)

Each T2 stride is either 1 or 2m+1, hence advances 1 modulo 2m. Over 2m steps it visits every residue, m positive-branch and m negative-branch sites, net advance Q. The same strand therefore repeats under Q=(2m) d. Since Q=2(S−2)(S−1) ≡4 (mod S) and gcd(4,S)=2 for m=4k, from any fixed residue modulo 2m visited on a selected strand, its translations by Q cover all congruence classes modulo S of that absolute parity.

The f2 sign has both + and − among each absolute parity (shift m is even and reverses it). Fix any r modulo S. Choose a site of a live second strand x₀ of the same parity with f2(x₀) negative; using Q translations choose x≡r mod S, still O2-live, with f2(x) negative. The second matching at x uses +d, so F3 there cannot use +d; nor can it use +m, since that unique short residual edge F2 points −m. Thus f3(x) is negative.

Also choose a live second-strand site x'≡r mod S with f2(x'+1) negative (choose the corresponding residue modulo 2m first, using both signs on its opposite parity; Q translations preserve it). Its long close is y=x'+d≡r−1 mod S. At y, the second matching uses −d. Since f2(y)=¬f2(x'+1) is positive by antiperiodic shift m, F3 at y cannot use −m either. Hence f3(y) positive. All these points can be chosen arbitrarily late on the true periodic tail.

If f3 were S-periodic, every r would therefore have negative sign by the first construction and positive by the second, contradiction. More concretely, both absolute parity classes contain positive and negative f3 sites even modulo Q. The shift +S modulo Q has gcd(S,Q)=2 (since Q≡4 mod S and S≡2 mod4), so its two cycles are exactly the two absolute parity classes. Each cyclic sign word is nonconstant, and therefore has at least two flips. This gives the exact general bound

    M = #{y mod Q : f3(y+S) ≠ f3(y)} ≥ 4.

It is generally much weaker than might be needed for actual large-cycle exclusion; no stronger bound currently established.

## Large singleton fourth orbit: necessary sign-change bound

Assume fourth O4 consists of one T4 strand, T4(x)=F3(x+S). Since F3 has additive Q-period, T4 induces a permutation modulo Q. A singleton lift stays over one residue cycle C of that permutation; let n be its cycle length. After n forward T4 steps, the physical point returns to its old residue modulo Q and has advanced wQ for some positive integer winding w. Thus the singleton set O4 has additive period wQ which shifts its active index by n. If n is odd, that translation swaps the two U-strands (the already proved alternating half-open intervals). There must be at least one T4 gap ≥S+2: otherwise every gap is 1 or 2 (the four possibilities are 1,2,2S−2,2S−1), forcing O4 density≥1/2; O4∩(O4+S)=∅ forces density≤1/2; equality with all gaps 2 is impossible because S is even and O4 then a whole absolute parity. Hence at least one fifth candidate has the direct gap witness, and by the period translation swapping candidates both do. So a collision-free candidate requires n even.

Let n even and suppose a U candidate has no opposite N² collision. Its own active interval gaps must be 1 or 2, by the direct witness for long ones. As active indices traverse C exactly once in n consecutive T steps, one of the two index parity halves of C consequently consists only of x with f3(x+S) negative. The entire Q-residue permutation F3 is a fixed-point-free involution (all displacements nonzero of magnitude at most d<Q); its sign flips under F3, so exactly Q/2 of its residue sites have negative f3.

Put r=Q−n. The other index-parity half of C can thus contain at most r/2 extra negative sampled signs f3(x+S). Along the cyclic list x,T4(x),..., two successive sampled signs fail to alternate only when this other-half site is also negative, since every first-half site is negative. Each such extra site contributes exactly two possible adjacency failures. For any x∈C, involution gives f3(T4(x))=¬f3(x+S), so failure of alternation among the sampled signs at x and T4 x is exactly the event f3(T4 x+S)≠f3(T4 x). Since T4 permutes C, at most r of the M sign changes are in C, and at most r outside. Consequently a necessary condition for a collision-free singleton fifth candidate is

    n even,     M ≤ 2(Q−n).

In particular n=Q is absolutely impossible: it would force M=0, contrary to the first theorem. More generally the true finite M can be used as a sufficient collision-admitting obstruction whenever M>2(Q−n). This does not currently prove that inequality for every real Type B group or every arbitrarily large incomplete residue cycle. Count M is a property of the lower mature F3, and the argument does not assume periodicity of the fifth matching.

No claim of a fully general mixed-gap or multi-live theorem, no new origin count and no stock Lean check.

Main dot independently reviewed the T2/Q residue coverage, half-negative involution count, adjacency-failure bijection, and odd winding swap; paper-only, no full stock verification.
