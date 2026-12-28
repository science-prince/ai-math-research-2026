# Robust short-window prime witnesses for A033188

This strengthens the prior density-one result to *many* witnesses and, with a modestly longer polylogarithmic window, to *almost every tested prime* for every multiplier. It is still a density theorem, not the all-p registered H2.

For prime p let D_p=(p-1)#. For 1<=j<p and prime q>p call q a witness if no 1<=s<=q-p satisfies s D_p j=p mod q, and if q<p+D_p. All primes in the polylogarithmic windows below meet the latter size bound when p is large. For fixed C define
    W_C(p) = { q prime : p<q<=p+(log p)^C }.

**Theorem 1 (many witnesses).** Fix A>0 and C>2(A+1). Except for O_{A,C}(pi(X)/(log log X)^A) primes p<=X, every j in 1..p-1 has at least
    c_{A,C} (log p)^(C-1) / (log log p)^A
witness primes in W_C(p), for some constant c_{A,C}>0. In particular the minimum witness count grows as a power of log p on these rows, not just one.

**Theorem 2 (witness fraction tends to one, uniformly in j).** Fix A,B>0 and C>2(2A+B+1). Except for O_{A,B,C}(pi(X)/(log log X)^A) primes p<=X, every j in 1..p-1 has all but at most
    O_{A,B,C}((log log p)^(-B)) * |W_C(p)|
of the primes in W_C(p) as witnesses. On the same retained rows one can arrange
    |W_C(p)| >= c_{A,B,C} (log p)^(C-1)/(log log p)^(2A).
Here the interval is the whole window attached to p, not just a specially chosen suffix. The proportion is asserted simultaneously for all j and only for p outside the exceptional set.

## Input from true primorial recurrence

The local affine elimination in the existing science-prince A033188 proofs applies to an arbitrary cofailure subset, not only a block of consecutive primes: take successive primes p=p_0<...<p_h=u and fixed j_p<p, j_u<u. Suppose eligible q in a set S satisfy u<q<=p+H' and both rows fail at q. The relation D_u/D_p=prod_{i=0}^{h-1} p_i is exact for the true primorial. The same nonwrap elimination, if 20 H' (H'^(h+2))^3 < p, gives one integer N, 1<=N<=100 (H')^(4h+12), and for every q in S, a=q-p and 1<=s<=a with a^2|Ns. Importantly, that proof uses only the rows in S to pick a base row or a nonparallel pair and to force the consequence for other rows in S; nothing requires absence of witnesses at any q outside S. When S is empty the bound is automatic. See the earlier DENSITY.md/RATE.md for the original affine lemma and the short-witness-window-PROOF.md for all arithmetic details of this local version and the divisor estimate.

For 0<sigma<1 the count of such distinct positive offsets <=H' is at most
    (H')^(1-sigma/2) exp(K_sigma (1+log N)^sigma).
This follows by grouping a by g=gcd(a,N), using a<=g^2, estimating at most min(H'/g,g) offsets for a divisor g|N, and bounding the sum by (H')^(1-sigma/2) times the Euler product for g^(-1+sigma).

Put Y=log X, L=log Y and H=floor((Y/2)^C), and work only on (sqrt X,X] (discarding <=sqrt X rows is negligible). Then W_C(p) includes the prime suffix of its original length-H block. Also every prime in W_C(p) is <p+D_p: D_p>=p for p>=5 and (log X)^C<sqrt X. In applying the lemma take H' any fixed-C multiple of H sufficient to contain the relevant extended block. For h<=d=floor(L^D), log N=O_{C,D}(L^(D+1)) and 20 H' (H'^(h+2))^3 < p for large X. Whenever C>2(D+1) choose 2/C<sigma<1/(D+1). The cofailure bound is uniformly
    |S| <= R = K H^(1-sigma/2) exp(K L^((D+1)sigma))
for a fixed constant K. In particular (Y/H)R = exp((1-C sigma/2+o(1))L), which decays faster than any inverse power of L. All claims about R below only need this last property.

## Proof of Theorem 1

Use D=A and T=floor(H/(Y L^A)). Within each original (unextended) block discard its last K_1=ceil(R)+2T+1 primes, or all primes in a shorter block. A row is bad if some j has fewer than T witnesses in its *whole* W_C(p). If two undiscarded bad rows p<u are within d=h_0 prime positions (where h_0=floor(L^A)), there are at least K_1 original-block primes after u. These belong to both W_C(p), W_C(u). For their two chosen j values, at most 2(T-1) of those primes witness at least one row. More than R therefore give common failures, impossible by the local affine bound. Retained bad rows are separated by more than d in prime order, so their count per block is at most the original prime count divided by d+1 plus 1. Altogether the bad count is at most
    pi(X)/(d+1) + O((X/H+1)(1+R+T)+sqrt X).
After division by pi(X), using pi(X)>>X/Y, this is O(L^-A) because (Y/H)T<=L^-A and (Y/H)R=o(L^-A). The prescribed T is comparable to (log p)^(C-1)/(log log p)^A for sqrt X<p<=X.

## Proof of Theorem 2

Use D=2A+B, with d=floor(L^D), eta=L^-A, and epsilon=L^-(A+B). For each original length-H block I_b let its extended universe U_b consist of all primes from the beginning of I_b to its end plus ceil(Y^C). Thus W_C(p) is a subset of U_b for all p in I_b. Write U=|U_b|. This universe has length at most a constant-C multiple H'=K_C H, and each prime occurs in at most K_C extended universes. Hence sum_b U=O_C(pi(X+ceil(Y^C)))=O_C(pi(X)).

1. Discard all block rows if U<max(2R/epsilon^2,H/(Y L^A)). The number discarded is
   O((X/H+1)(R/epsilon^2+H/(Y L^A))) = O_{A,B,C}(pi(X)/L^A),
   using that (Y/H)R defeats any L power and the elementary lower bound pi(X)>>X/Y.

2. Discard the last ceil(eta U) primes of each original block, or all if it contains fewer. This costs at most eta sum_b U + O(X/H+1)=O_{A,C}(pi(X)/L^A). For every retained p the original suffix contains at least ceil(eta U) primes beyond p, all in W_C(p). Thus |W_C(p)|>=eta U, and the thin-block threshold proves the desired lower bound on |W_C(p)|. The choice to charge the tail against the *extended* U is crucial; it controls the fraction in the whole attached window regardless of how the primes cluster at block boundaries.

3. Within each original block split its list of primes into consecutive groups of d+1 (and one last possibly shorter group). A retained row p is bad if for some j it has at least F=ceil(epsilon U) failures in W_C(p). Choose one such j and **truncate its failure set to exactly F primes**, denoted A_p. Every A_p is contained in the same U_b. Within a group two different rows have prime-order distance <=d, and all primes in A_p intersect A_u are after the later row and within H' of the earlier. Thus |A_p intersect A_u|<=R, by the cofailure version of the true-primorial affine lemma.

4. Let m be the number of bad rows in one group, and z_r the number of their sets containing r in U_b. Then sum_r z_r=mF, and
   sum_r z_r^2 = sum_r z_r + 2 sum_{p<u}|A_p intersect A_u|
                <= mF + m(m-1)R.
   Cauchy-Schwarz gives m^2 F^2 <= U(mF + m(m-1)R). For m>0 divide by m. Since the retained block has U>=2R/epsilon^2 and F>=epsilon U, one has U R<=F^2/2. Consequently m<=2U/F<=2/epsilon. Multiplying by the number of groups bounds the bad rows by
   O(epsilon^-1(pi(X)/(d+1)+X/H+1)) = O_{A,B,C}(pi(X)/L^A),
   because epsilon^-1/(d+1)=O(L^(A+B-(2A+B)))=O(L^-A), and the block-end term is exponentially smaller in L (as C>1).

Every other row has, simultaneously for all j, at most epsilon U failures, as its integer number is <ceil(epsilon U). Since |W_C(p)|>=eta U, the failure fraction is at most epsilon/eta=L^-B. The conversions log p in [Y/2,Y] and log log p=L+O(1) absorb only constants. This proves both assertions.

## Scope
Both bounds are asymptotic paper proofs based on true cross-row primorial quotients, not guarantees for all choices of p or a universal proof of official H2. They are about primality and prime arithmetic progressions, not the independent existence of a prescribed progression. No empirical independence of residues is assumed or inferred, and the proofs do not refer to the finite 10^7 census. Bypassing individual congruence obstructions is possible for almost every row and most eligible short-window primes, but the sparse collection of potential exceptional rows remains uncontrolled.
