# Cubic order replacement: no ideals, no class groups, no ramification

Dot / Deeper. This elementary algebra may replace the ideal-theoretic parts of the direct simultaneous determinant and its first-billion refinement. It does not change either numerical cutoff or the status of the complete cubic proof. It offers a substantially smaller Lean algebra module.

Let p>q be odd primes, m>=14 even, and p^3-p=q^m-q. Set F(X)=X^3-X+q and choose a root beta, with the real embedding beta=-u as in the direct paper. An integer cube minus itself is even; by the rational-root test, F is an irreducible cubic over Q. Use O=Z[beta], free over Z with basis 1,beta,beta^2, because F is monic and beta has degree three. No claim about the maximal order is required.

## 1. Multiplication matrices and norms in this basis

For z=a+b beta+c beta^2 in O (or rational coordinates in K=Q(beta)), multiplication in the basis above is the matrix

    M(z) = [ a   -q c     -q b ]
           [ b    a+c     b-q c]
           [ c    b       a+c  ].

This follows by direct reduction beta^3=beta-q and beta^4=beta^2-q beta. Let N(z)=det(M(z)). Matrix multiplication gives M(zw)=M(z)M(w); hence N is multiplicative and integral on O. Equivalently, for the three distinct roots beta_i, the matrix whose i-th row is (1,beta_i,beta_i^2) is an invertible Vandermonde matrix. Left multiplication by it intertwines M(z) with the diagonal matrix formed by the three evaluations z_i=a+b beta_i+c beta_i^2. Thus N(z)=prod_i z_i, and nonzero z has nonzero norm. For z in O with N(z)=1, its inverse lies in O: the first column of adj(M(z)) is an integer vector mapped by M(z) to (1,0,0)^T.

For Lean one may either use the polynomial quotient or explicit triples, with multiplication

    (a,b,c)*(d,e,f)
      = (ad-q(bf+ce), ae+bd+bf+ce-qcf, af+be+cd+cf).

The detector M and determinant are ordinary matrices; their relation to root evaluation uses only finite linear algebra.

## 2. The unit U by the exact difference of powers

Let s in {1,-1} satisfy p=s modulo q and H=(p-s)/q in Z. Such a sign exists from q|p(p-1)(p+1) and p!=q. The element

    V = sum_(j=0)^(m-1) (p-s)^(m-1-j) (beta-s)^j

is in O and satisfies (p-beta)V = (p-s)^m - (beta-s)^m. Also

    (p-beta)(p^2+p beta+beta^2-1)=F(p)=q^m.

It follows that

    U = H^m (p^2+p beta+beta^2-1) - V
      = (beta-s)^m/(p-beta)

belongs to O. Its norm is N(beta-s)^m/N(p-beta)=(-q)^m/q^m=1. Thus U and U^(-1) both lie in O by the preceding adjugate observation. This replaces the ideal factorization proof of integrality.

## 3. The low unit norm bound by an elementary residue map

Evaluation beta=0 modulo q defines the ring homomorphism O -> Z/qZ sending a+b beta+c beta^2 to a modulo q, since F(0)=q. Applying it to (p-beta)U=(beta-s)^m gives s*U=1, hence U=s. The inverse also maps to s since s^2=1. For either choice gamma=U or U^(-1), gamma-s thus has its first coordinate divisible by q. In its multiplication matrix the whole first row is divisible by q, so q divides N(gamma-s).

Choose gamma with real embedding >1 as in the direct paper (U>0 and U!=1, established by the real logs). Because N(gamma)=1 its nonreal conjugates both have modulus gamma^(-1/2). Thus N(gamma-s) is a positive integer less than 8 gamma and divisible by q. This gives precisely the real unit lower bound in both the 6000 and 1000 proofs, without any reference to primes of a number field.

## 4. The determinant norm lower bound using one algebraic denominator

Let alpha_1=U^3 and alpha_2=(beta-s)^3/(-q), as in the direct argument. Then

    alpha_2 = (beta-s)^2/h,    h = beta(beta+s),    N(h)=q^2.

Indeed beta(beta-s)(beta+s)=-q, and N(beta)=N(beta+s)=-q, via F(0)=F(-s)=q. Both alpha_1 and alpha_2 are nonzero and have norm 1.

In the determinant expansion each permutation term is an integer coefficient times alpha_1^A alpha_2^B with A,B nonnegative integers. Let n_min and n_max be the minimum and maximum B among the finite, nonempty family of permutations (including zero-coefficient terms is harmless). The centered capacity estimate says n_min,n_max lie between M_2-G_2 and M_2+G_2, so D=n_max-n_min is a nonnegative integer with D<=2G_2. Factoring out alpha_2^n_min and multiplying by h^D makes each term integral: if j=B-n_min then 0<=j<=D and that term has an integer coefficient times

    alpha_1^A (beta-s)^(2j) h^(D-j).

The resulting element Z=h^D alpha_2^(-n_min) Delta lies in O and is nonzero. Hence |N(Z)|>=1, and multiplicativity gives

    |N(Delta)| = |N(Z)|/q^(2D) >= q^(-2D) >= q^(-4G_2).

Here D=0 or n_min=0 causes no exception. No splitting primes, local valuations, Dedekind criterion, ring of integers or unit theorem enter. The argument uses only the rank-three order, its multiplication determinant, and the already-selected nonzero interpolation minor.
