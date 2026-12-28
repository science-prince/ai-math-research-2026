# A033188: exact obstructions to simultaneous persistence across nearby primes

Target: original queue #21, official oeis-a033188.R1.H2.R1.H2. Let p be prime, D = (p-1)#, and for each tested prime q>p let a=q-p. A failing multiplier is an integer 1<=j<p for which s D j = p mod q for some 1<=s<=a; this s is unique. All tested primes satisfy a<=H. The results below concern the same fixed p and D, not simultaneous failures in different p-rows. Assume H^2<p for the pair dichotomy. The natural constraints are used only to prove implications about joint survivals, not assumed for the official H2.

## Strong pair dichotomy
Let j and k be distinct multipliers failing at two distinct tested primes q_i=p+a_i, with complements s_i,t_i. Since q_i does not divide D, there are integers c_i such that
  s_i j - t_i k = (p+a_i)c_i, |c_i|<H.
Each summand on the left is between 1 and H(p-1), so the absolute difference is less than Hp. Set w=s_2 t_1 - s_1 t_2; then |w|<=H^2.

**Parallel case, w=0.** Put E=s_1 j-t_1 k. It is divisible by q_1, and by q_2 since s_2 E=s_1(s_2 j-t_2 k) and 0<s_2<=H<q_2. Thus q_1 q_2 divides E; as |E|<Hp<p^2<q_1 q_2, E=0 and parallelism also gives s_2 j=t_2 k. If E=0 at even one tested prime, then at any tested prime q with joint complements s,t, cross-multiplication shows that q divides s t_1-t s_1: multiply (s j-t k) by t_1, then substitute t_1 k=s_1 j and cancel j. Its magnitude is <=H^2<q, so it is zero and the new products agree. Thus equality of the actual products is an equivalence relation on joint survivors, and parallel pairs are exactly those in the same class. For any fixed product vector N_i=j s_i, the entire class is precisely the positive divisors u of gcd_i N_i satisfying max_i ceil(N_i/a_i)<=u<p. In one direction u's complement is N_i/u; in the other, any with these constraints is a valid multiplier with that complement. Distinct classes have nonzero determinant and nonzero c_1,c_2.

**Transverse case, w != 0.** Cramer's identities give w j=K p+K_0 and w k=L p+L_0, where
  K=t_1 c_2-t_2 c_1, K_0=t_1 a_2 c_2-t_2 a_1 c_1,
  L=s_1 c_2-s_2 c_1, L_0=s_1 a_2 c_2-s_2 a_1 c_1.
The coefficients satisfy |K|,|L|<=2H^2 and |K_0|,|L_0|<=2H^3. At **any** tested prime q=p+a where j fails, including if k does not fail that particular prime,
  D * V + U = 0 mod q, U=a w, V=s(K_0-a K).
Here both U and V are nonzero mod q: prime q does not divide a or w by the bounds and w!=0; then the equation shows q cannot divide V. Also |U|<=H^3 and |V|<=4H^4. Thus one certified residue outside this explicit small-height rational set at a tested prime eliminates **joint** survival of any transverse pair there, not necessarily existence of a single survivor. This conclusion does not assume p>5H^4, only H^2<p.

When p>5H^4 and both j,k also fail at another q=p+a with complements s,t, write s j-t k=(p+a)c. Substitution gives X p+Y=0 with X=sK-tL-wc and Y=sK_0-tL_0-awc. Each term bounds |Y|<=2H^4+2H^4+H^4=5H^4<p. The multiple Y must be zero, hence X=0 and s R_j=t R_k, where R_j=K_0-aK and R_k=L_0-aL. Both R_j,R_k are nonzero mod q (reduce wj and wk modulo q), so opposite signs reject joint survival. For equal signs, let d=gcd(|R_j|,|R_k|); the primitive ratio has max component max(|R_j|,|R_k|)/d. If that exceeds a, there are no allowed complements. Additionally
  K L_0-L K_0 = w (a_2-a_1)c_1 c_2 != 0,
so d always divides this fixed nonzero resultant. The third-prime test can therefore rule out joint persistence without assuming that different primorial residues are random.

## Evidence and what these results do not prove
The exact enhanced prefix-tree replay enumerated all 664,533 prime p with 199<p<=10^7. After two successor primes, 664,284 rows had no survivors, 204 had size 1, 35 had size 2, 5 had size 3, and 5 had size 4. Forty multi-survivor rows were entirely proportional and five entirely transverse (p=619,859,1327,3121,13967), none mixed. The third prime cleared all 249 cases. Proportional/transverse labels follow exact cross-products on the first two complement rows; the stronger p>5H^4 third-ratio assumption is *not* claimed in these small examples.

The "at most three successor primes" conjecture is consistent with this finite experiment on p>199; it is false if extended to all primes. For p=31,j=10, the first four tested primes are 37,41,43,47; complements are 1,7,4,42 and the upper limits are 6,10,12,16. For p=47,j=25, they are 53,59,61,67; complements are 5,1,10,57 and upper limits are 6,12,14,20. Both examples uniquely fail the first three and succeed at the fourth *for the given j*. They are below 199 and do not refute registered H2 or the p>199 three-prime conjecture. Uniform-random residue heuristics are unproved and may fail due to the exact correlations above.

There is a simple logical barrier: for any fixed p,j and fixed finite set of primes q>p, the Chinese remainder theorem permits a surrogate D'=D L with D' j = p mod each q, taking s=1 throughout. Indeed q divides none of D,j,p, and one can choose L in the required simultaneous nonzero residues and arbitrarily large. This does not describe the real primorial, but proves that being a multiple of the small primes and a unit at test primes, even with a lower size bound, does not exclude a singleton survivor. A proof ruling out all singleton survivors must use additional primorial structure or choose a witness depending strongly on D. Neither the 10^7 program nor the strict Init algebra proves official H2.

## Verification boundary
Successor-structure-core.lean was checked with Lean 4.33.1, one worker, --trust=0 and -DwarningAsError=true, EXIT0 in 5 s. Its ten reported declaration audits contain only propext and/or Quot.sound. These kernel declarations verify algebraic and size implications (including nonwrap_prediction and the resultant identity); the linkage from the registered congruence, complete proportional class, and arithmetic reasoning above are textual here. The separate exact census is a deterministic program with 1263 direct modular-prefix checks and 121116 independent complete small all-j tests, not a Lean census. No official Mathlib/check.sh verification, no new official PR, no full H2. 
