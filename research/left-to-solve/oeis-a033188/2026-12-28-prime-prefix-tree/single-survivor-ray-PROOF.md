# A033188 single-survivor exact CRT ray test

Fix a prime p and D=(p-1)#. For two distinct test primes p<q_1<q_2 put a_i=q_i-p and r_i=[pD^{-1}]_{q_i} in 1..q_i-1. For 1<=j<p, joint failure at the two primes with complements s_i in 1..a_i means s_i j=r_i mod q_i. Set
  M=q_1 q_2, delta=q_2-q_1,
  C=s_1 s_2 delta,
  T=s_2 r_1 q_2-s_1 r_2 q_1,
  R=[T]_M.
Here the square brackets denote least nonnegative residues. Then joint failure with these fixed complements is *exactly* the congruence C j=R mod M. This determines a short one-sided modular ray (the speed is C).

Proof: the exact integer identity is
  T-Cj=(s_1 q_1)(s_2 j-r_2)-(s_2 q_2)(s_1 j-r_1).
If both hits hold, each summand is a multiple of M. Conversely reducing modulo q_1 cancels s_2 q_2 and reducing modulo q_2 cancels s_1 q_1. These cancellation factors are units whenever s_i<min(q_1,q_2); this holds in the intended p<q_1<q_2<=p+H, H<p short window. The general algebra requires these units explicitly, not the short-window inequality itself.

If C(p-1)<M, no wrap occurs, and there is a joint failure for some j iff 0<R<=C(p-1) and C divides R, with the unique value j=R/C. It suffices to have H^3<p since s_i,delta<=H, and the computable sharp worst-case no-wrap test for the whole row is a_1 a_2 delta (p-1)<M. In the general (possibly wrapped) case, replace R by R+kM, k>=0, restricting 0<R+kM<=C(p-1). For a third prime q_3, choose a shared s_2 and independently compute the second ray from q_2,q_3. The triple survives iff the positive quotients from those two rays agree and are <p. Under no wrap the comparison is exactly R_12 C_23=R_23 C_12 after both individual positive-divisibility tests. This formulation applies even when there is only one competing multiplier, unlike transverse-pair methods. It is a completely explicit per-row criterion, not a proof that the real primorial residues avoid these rays for all p.

## Reproducibility
The independent CRT ray loop was cross-checked against direct inverse-set intersection in every prime row 199<p<=1,000,000. All 78,452 rows and 33,417,860 supplement pairs agreed. Out of 33,393,224 no-wrap pairs, 602,300 entered the allowed positive interval (1.80%); after exact divisibility and outlier/wrap handling the true total is 219 joint multipliers, 145 singleton rows. There are 16 true wrapped pairs and 209 rows with at least one wrapped complement pair; never drop wrap cases solely because a gap looks small. The third prime clears all of these actual joint failures. Integer multiplications were checked safe (below the exact JS integer limit) for this experimental cap; prefix product remainders themselves use BigInt. This experiment is not an extension of the original 10^7 cap and proves no new all-p assertion by itself.

Six kernel audits in the native Init core are standard-only (propext, Quot.sound); strict Lean 4.33.1 EXIT0 in 2 s. The modulo-ray equivalence, uniqueness under no-wrap, and sufficient H^3<p bound are Lean-checked. The third-ray consequence and census are respectively paper and exact software replay. No official stock/check.sh or full H2 asserted.
