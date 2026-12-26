# A384193: two edge strips of triangular rule 210

## Scope

This is a local mathematical result for the triangular cellular automaton underlying [OEIS A384193](https://oeis.org/A384193), original queue #86. It is not an official Lean task submission or a proof/refutation of the entire central-slice conjecture. In particular, the scoped exclusion of **odd spatial steps reaching the moving outermost bit** says nothing about even steps or periodicity confined to an interior region. The exact official wording and current status were not rechecked in this offline work. The earlier local Strip.lean recurrence and personal PR #355 (a finite-width eventually periodic whole-strip and center-slice analysis, treating depths through 1024) are credited. This note instead proves exact all-width formulas for two adjacent edge bands and an odd-step obstruction uniform in step size. No priority claim.

## Lattice and the two-step map

Let a site be (x,y,z) in Z^3 of sum 0 or 1. Neighbors of a sum-zero site are obtained by adding one to one coordinate; those of a sum-one site by subtracting one. Start with just (0,0,0) alive. The update flips a site's bit iff exactly one neighbor is alive. Write Q(a,b,c) for exactly one, and use xor for addition of bits throughout. The two phases of the triangular lattice must not be interchanged at a fixed time.

If the sum-one class is empty at time 2n, then at time 2n+1 the sum-zero class has not changed, and each sum-one bit is Q of its three sum-zero neighbors. On the next step those bits flip by exactly the same Q, so the sum-one class is empty again. This proves the assertion for every n. At odd time the original sum-zero slice is just carried forward from its preceding even time.

In reduced time n define C(n,i,j) to be the sum-zero bit at (n-j,i-n,j-i), at original time 2n. The original neighborhood formula gives
    C(n+1,i,j) = a xor Q(Q(a,b,c),Q(a,d,e),Q(a,f,g)),
where the old C bits used are
    a=(i-1,j-1), b=(i-2,j-2), c=(i-1,j-2),
    d=(i,j), e=(i,j-1), f=(i-1,j), g=(i-2,j-1).
All old coordinates are componentwise at most (i,j). Induction gives zero if i or j is negative. On either boundary this simplifies to Pascal addition mod 2:
    C(n,i,0)=p_n(i), C(n,0,j)=p_n(j), p_n(r)=binom(n,r) mod 2.
Here p_n(r) is zero outside 0≤r≤n. Pairing Pascal steps gives p_(2m)(2k)=p_m(k), p_(2m)(2k+1)=0, and p_(2m+1)(2k)=p_(2m+1)(2k+1)=p_m(k). These identities hold also for signed k with the zero convention.

## South adjacent strip: closed form and least period

Put S_n(i)=C(n,i,1). With a=p_n(i-1), d=S_n(i), e=p_n(i), f=S_n(i-1), g=p_n(i-2), its rule reduces to
    S_(n+1)(i)=a xor Q(a,Q(a,d,e),Q(a,f,g)).
Then for every m≥0 and signed k,
    S_(2m)(i)=0,
    S_(2m+1)(2k)=p_(m+1)(k),
    S_(2m+1)(2k+1)=p_m(k).

Proof: start with the empty n=0 strip. Given the strip empty at n=2m, the Pascal parity rules give the even-index output p_m(k) xor p_m(k-1) and the odd-index output p_m(k), as displayed. On the next step, let u=p_m(k), v=p_m(k-1). For i=2k, the two inner triples (a,d,e) and (a,f,g) are (v,u xor v,u) and (v,v,v). For i=2k+1 they are (u,u,u) and (u,u xor v,v), since a=p_(2m+1)(2k)=u. In each case both Q outputs are zero: a, b, a xor b never contain exactly one 1, and a constant triple never contains exactly one 1. The outside a cancels Q(a,0,0), so the next even strip is empty.

The least temporal period of p_n(k) for k≥0 is P_k=2^bit_length(k), with bit_length(0)=0. The parity identities iterate to the submask criterion k & n = k, so P_k is a period. For k>0, P_k/2≤k<P_k and p_k(k)=1, p_(k-P_k/2)(k)=0, which excludes the half-period. Any eventual period of a globally P_k-periodic sequence extends to a global period by selecting sufficiently late representatives modulo P_k. The least global positive period divides P_k by Euclidean subtraction of periods. Therefore P_k is least even among eventual periods. The shift by one in p_(m+1) does not alter this least period. Since S has only odd times nonzero, every period of S must be even: each stream has a 1 (indeed infinitely many), and an odd shift would move a 1 to an even time. For either i=2k or i=2k+1, its exact least reduced-time period is 2P_k, already from n=0. The Lean file verifies the closed formula, Pascal period upper bounds and diagonal support. The minimality deduction above is written proof.

In the strip S, the population at n=2m+1 is 2^popcount(m+1)+2^popcount(m); at even n it is zero. Summing over 0≤n<2^(h+1) gives exactly 2·3^h+1, since the sum of 2^popcount over 0≤m<2^h is 3^h. In particular at n=2^k+1, k≥2, the entire south strip consists of two groups of cells at i=0,1,2 and i=2^k,2^k+1,2^k+2, with a long empty gap. These population statements are paper deductions from the closed formula; the sums also have finite replay.

## West adjacent strip: synchronized reset and dyadic temporal period

Put W_n(j)=C(n,1,j). The transition uses a=p_n(j-1), b=p_n(j-2), f=p_n(j), d=W_n(j), e=W_n(j-1), and is
    W_(n+1)(j)=a xor Q(Q(a,0,b),Q(a,d,e),Q(a,f,0)).
At n=2m, if p_m(k)=1 then W_(2m+1)(2k+1)=1 regardless of older strip bits. Indeed a=1,b=f=0 so two of the outer Q inputs are 1. At the even index 2k, if p_m(k-1)=p_m(k)=1, then W_(2m+1)(2k)=0 regardless of older bits, since a=0 and again two of the outer Q inputs are 1.

Let P=2^k, k≥1. For each 0≤j<P, p_(P-1)(j)=1, and at time P-2 its even-index values through that width equal 1. Thus immediately before the reset W_(P-1)(j) is 1 exactly for j=0 or odd j (j=0 uses the axis p_(P-1)(1)=1). At the next time, W_P(j) is 1 exactly for j≥2. For j≥2 the three Pascal inputs at time P-1 are all 1; the middle Q in the last display is zero, since either j or j-1 is odd and that W input is 1. At j=1 the middle Q is also zero and b=0, giving zero. At j=0 the boundary p_P(1)=0. The same two profiles hold at time lP-1 and lP for every positive integer l because the Pascal inputs of those widths are P-periodic. From the profile equality at P-1 and 2P-1, induction in the closed-width transition proves that P is a temporal period of the entire west strip width 0≤j<P from n=P-1 onward. For the joint vector including its adjacent **boundary** p_n(j), the least eventual period is P: the highest power P/2 lies in the vector and p_n(P/2) has least period P by the previous argument. This does not assert that the west strip alone has that least period at each width, or that P-1 is the smallest possible preperiod. All profile and period upper claims are Lean theorems.

This asymmetry is with respect to the fixed moving coordinates, not a failure of permutation symmetry of the underlying lattice: at reduced time n=P the first P positions of one adjacent strip are all empty, while the other strip is fully occupied except its first two positions.

## Actual central OEIS slice

At original time t, use z=0 and spatial index r=x-y≥0. Even r means sum-zero orientation; odd r means sum-one orientation. At t=2n every odd spatial index is zero, while the outermost r=2n is C(n,0,0)=1. Thus for every odd p≤2n the two bits at 2n-p and 2n differ. No fixed odd step can govern a spatially repeating region that includes both of those outer-bit locations for all sufficiently large rows. This is not a statement about the temporal period of the central slice; it leaves all even spatial steps unaddressed.

## Reproduction

Run Lean 4.33.1 as: **lean --stdin --threads=1 --trust=0 -DautoImplicit=false -DwarningAsError=true < Edge.lean**. Its axiom checks contain only the ordinary propext, Classical.choice and Quot.sound. Run **python3 -B replay.py** with assertions enabled. The Python replay computes the original lattice literally via 3D neighbor-hit counts, independently compares it with bit-packed two-step geometry, and compares both to the held OEIS prefix. It checks finite strip identities using exact binomial coefficients, not the Lean Pascal recurrence. No network or live official verification was used.
