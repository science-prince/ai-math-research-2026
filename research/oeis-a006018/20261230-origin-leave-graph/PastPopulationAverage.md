# Exact time-average population identity for the mature past queue

dot/Wider, GPT-6.2 Sol(max), 2026-12-30. Supplement to PastPendingLyapunov; a reformulation of the positive-plateau obstruction, not a proof that genuine origin reaches zero.

Use its exact 2r-lane, lower-forbidden ages 1,...,m−1 model with L=m+r−1 and finite pendings a_g(n). Suppose the relative age states return after a positive period P. For a full initial segment of genuine rows, eventual periodicity follows independently from the preceding reverse energy bound, so this is not an additional conjecture about that process. For a mature block, the earlier closure bound likewise gives finite relative states once old edges have all closed; the exact model then repeats deterministically. Let S(n) be its distinct closed ages and K(n)=|S(n)|. Write
    A(n)=sum_{g>=1} a_g(n),
    W(n)=sum_{g>=1} g a_g(n),
    J(n)=sum_{g in S(n)}g − m K(n) − K(n)(K(n)−1)/2.
Here J>=0 because the selected ages are distinct integers at least m, whose least possible sorted list is m,...,m+K−1 (also valid for K=0). None of these expressions counts the unknown future partner, only the current past-state and current greedy choices.

The exact chronological update gives
    A(n+1)=A(n)+2r−2K(n),
    W(n+1)=W(n)+A(n+1)−sum_{g in S(n)}g.
Indeed each unclosed membership gains one age, each new birth has age one, and each selected old age is deleted, so the displayed weighted update follows without any extra parity premise. Averaging over a full literal state period (overbars) telescopes to Kbar=r and Abar=overline(sum S). The latter and the definition of J yield
    Abar − [r m + r(r−1)/2] = (1/2) overline((K−r)^2) + Jbar.
The bracket is exactly sum_g f_g, for f defined by PastPendingLyapunov. This is an exact rational identity with nonnegative terms, valid without synchronization assumption. The excess is at most the constant L1 plateau energy E because pointwise A−sum f = sum e_g <=sum |e_g|=E.

Moreover Abar equals that minimum iff E=0. Necessity of the moment equality from E=0 is immediate from a=f. Conversely, equality forces every K=r and J=0, as each variance/skip contribution is nonnegative. The only size-r set of ages with minimal sum is S={m,...,L}; there are exactly r births at every step. The precise update then shifts all deviations e_g one age forward, injecting zero at age one and creating no other deviation. Explicitly e'_{g+1}=e_g for every g>=1, because S has precisely the ages where f drops by one. With finite-support e, repetition under such translation implies all entries zero: if any nonzero exists, its maximal age would grow by 1 each step, contradicting periodic return. Equivalently the old finite memberships are washed out and the unique periodic age profile is f. Therefore every **positive** periodic E plateau has strictly positive mean population excess; it may have constant K (zero variance) but must then have positive mean skip cost.

Thus the genuine H1 radius-r condition for the full Q=2r prefix (m=1) is equivalent to attaining the minimum periodic average number r(r+1)/2 of pending memberships. This is another exact statement of the remaining true-origin problem. Neither the lower bound nor its equality characterization provides the upper bound for the genuine L_3 trajectory. Previously constructed abstract synchronized positive plateaus remain compatible with these identities.

## A useful caution: constant births is not sufficient in general

For every m≡1 (mod4), take r=2, L=m+1, S=m+1, T=m+2. Four two-sided lanes can be defined exactly by their signed displacements:
    H1: +m on even x, −m on odd x;
    H2: +S on 0<=x mod2S<S, −S otherwise;
    H3: the opposite signed ±S choice to H2;
    H4: +T on odd x, −T on even x.
All are fixed-point-free involutions, disjoint, and allowed after a lower exact radius m−1. H1's +m is the first allowed positive value, while the negative candidate −m has its earlier mate (opposite parity), so greedy holds. For each opening of H2 or H3, write x as start of its length-S opening block plus 0<=u<S; the opening block starts at an even site. The smaller compact candidates within their radius are ±m. At even x the +m slot is used by H1 and y=x−m lies in the preceding closing block (u even <=S−2), so its same-lane mate is still earlier than x. At odd x H1 uses −m and y=x+m lies in that lane's following closing block (u odd>=1), with mate y−S=x−1<x. The alternative −S candidate is already used earlier (by the row bound and disjoint involution), as are all more negative values. The complement H3 remains greedy after H2 removes the other ±S slot. H4 opens only on odd x, where H1 uses −m and H2/H3 fill ±S. Its remaining smaller permitted positive candidate x+m is even and H4 closes there at x−2<x; negative −T or farther values are unavailable by bound and the involution. This checks the complete greedy test.

At even cut 0 the crossing counts are ( (m−1)/2, 0, S, (m+3)/2 ), all even precisely for m≡1 mod4 in this displayed orientation. Each of H1/H4, H2/H3 contributes exactly one birth at every site, so K=r=2 identically. The H4 +T openings occur at every odd site, persist outside L, and the average skip Jbar=1 (J=2 on even columns, 0 on odd columns). Every age profile has no negative error: each past endpoint had exactly r births and at most one closure per eligible age, so a_g>=f_g. Consequently E=A−sum f=1 identically. This is a synchronized abstract constant-birth positive plateau, NOT a model with the H1 block parameters r=4,m≡0 mod4. In this odd-energy example the stable profile would itself have odd crossing count sum and cannot be synchronized. Thus a general proof using only zero birth-count variance is impossible; this does not decide the stronger H1-specific possibility.

## Integer diagnostic

For exact finite periodic replay, multiply through by 2P to avoid fractions:
    2 sum_n A_n − P(2rm+r(r−1))
       = sum_n (K_n−r)^2 + 2 sum_n J_n.
The accompanying independent diagnostic uses literal signed periodic matchings of the approved sharp odd-k abstract family, and several known genuine full-prefix and mature-block relative age state returns. It reports exact integer sums, state return, and comparisons. Any smaller unfinished run is explicitly excluded from the periodic identity, not used as a counterexample. No extra real k is certified.

Independent main-dot verification: the mean identity and equality characterization were paper-reviewed, and independently full-physical greedy, involutions, synchronized crossing parities, E and J totals checked for the constant-birth synthetic m=1,5,9,13,17,21,25,49. Wider actual diagnostic covers the listed known populations and returns. These are not new original widths or official Lean/stock checks.
