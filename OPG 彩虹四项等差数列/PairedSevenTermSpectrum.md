# Rainbow AP(4) from a paired seven-term circuit and multiplicative Fourier control

Research stage, 2026-12-31, dot + GPT-6.2 Sol (Max), Wider. We prove a quantitative conditional rainbow theorem for almost-equinumerous four-colorings when the two merged color pairs have small multiplicative Fourier norm, including an explicit theorem for **arbitrary splits of the two quadratic cosets**. We separately analyze the fixed-point-free reflection subfamily. None of this proves the unrestricted official step.

Sources and prior work: the open cyclic-prime question is [Open Problem Garden: Rainbow AP(4)](https://garden.irmacs.sfu.ca/op/rainbow_ap_4_in_an_almost_equinumerous_coloring), attributed there to [Conlon's 2006 work](https://authors.library.caltech.edu/records/dgwdk-sq532). [Schubr's 23 December 2026 second edition](https://research.luminaryoddities.org/LO-2026-0431/v/2) verifies balanced colorings through p=43 and the exact largest possible minimum class size through p=37 by SAT and replay; its p=43 unbalanced minimum-class variant is not claimed solved. The **same five AP(4) windows of an AP(7)** and their even parity use for binary colorings appear in [Cameron–Cilleruelo–Serra, *On monochromatic solutions of equations in groups*, Theorem 4.4](https://ems.press/journals/rmi/articles/4745). We credit that window device, not claim it as new. Here it is applied to a second sign coloring *inside* preselected pairs of colors, and coupled to multiplicative Fourier control for the merged pair types.

## 1. Statement and conventions

Let p>7 be prime and n=p−1. Translate the distinguished center to 0 if needed. Pair the four colors as {0,1} and {2,3}; on G=F_p^× let A and B be their respective unions, with indicator functions I_A,I_B. Let α=|A|/n, β=1−α. In each pair assign one color sign +1 and the other −1. Define g_A,g_B on G to be these signs on their own pair and zero on the other. Write d₀=max(|Σg_A|,|Σg_B|). If the four original class sizes differ by at most one, deleting 0 changes just one class by one, so d₀≤2.

For a function f on G let widehat f(χ)=n^(-1)Σ_{x∈G} f(x)overline{χ(x)}, and write

    L = max(Σ_χ |widehat I_A(χ)|, Σ_χ |widehat I_B(χ)|).

Every nonempty indicator has ℓ¹ norm at least one by Fourier inversion. If A and B are unions of cosets of a subgroup of index m, only the m characters trivial on that subgroup occur; Parseval and Cauchy give L≤sqrt(m). There need not be any symmetry of the signs inside either pair.

Let R count **ordered** rainbow nondegenerate 4-APs whose four terms are nonzero: parameters (a,h), h≠0, with terms a,…,a+3h. Reversals are counted separately and there is no need to assume that a four-element set has only one possible progression order up to reversal. All other progression counts below use the same ordered convention, restricting to nonzero terms as indicated. We prove

    10 R ≥ n [(p−7)α^4 β^3 − (9 L^7+120 L^2) sqrt(p) − 30d₀].      (1)

Thus for almost-equinumerous colorings the error may be replaced by 150 L^7 sqrt(p). For p≥13 both merged densities are at least 1/3: each pair has at least 2 floor(p/4)−1≥(p−5)/2≥(p−1)/3 nonzero elements. In particular, if pair types are unions of cosets of an index m subgroup then there is a rainbow whenever

    p > 430,467,210,000 · m^7.

Indeed p−7≥p/2 in this range, 2·3^7·150=656100, and the stated integer is 656100². For any bounded L this is an asymptotic positive-proportion result, not simply one progression. The index-two case below admits a much smaller explicit threshold.

## 2. The two-level circuit

For a split 4-AP, meaning exactly two terms in each pair A,B, let u be the product of the two A-signs, and v the product of the two B-signs. Let D count split APs with u=v=+1 (each of the two pairs internally monochromatic), and R as above corresponds exactly to u=v=−1. A mixed pair of signs has u+v=0, so, over all split nonzero APs,

    2(D−R)=E,  where E=Σ_split(u+v).                              (2)

On a 7-AP label positions 0,…,6. Use the four windows (0,1,2,3), (1,2,3,4), (2,3,4,5), (3,4,5,6), and (0,2,4,6). Each position is used respectively 2,2,4,4,4,2,2 times. If the merged type pattern is 0011001 (0 for A), all five windows are split. The same is true of 0110011, 1001100, and 1100110. On any such pattern, multiply the seven signs as they appear in the five window products uv. The product is +1 by even incidence. Since the number of windows is odd, at least one has uv=+1; it is counted in D or R. No claim about small or pointwise correlation of individual signs is used in this step.

For a fixed ordered output AP with start a and step h, there is at most one ordered 7-AP giving it in each of the five slots: the first four allow base step h and start a−jh, j=0,1,2,3; the fifth allows base step h/2 and start a. Consequently a given ordered AP is counted at most five times. Distinctness of all seven terms uses p>7. If T counts nonzero ordered 7-APs with the first pattern only, or with all four patterns, then

    T ≤ 5(D+R) = 10R + (5/2)E.                                    (3)

## 3. Bounding the twelve quadratic terms by multiplicative operators

Fix an ordered split type pattern, which of the two pair products to sum, and the positions i<j of that pair. Let g denote its signed indicator. If its two entries are x and y=xt, with x,t∈G, the other entries are xL_u(t),xL_v(t), where for any other position k

    L_k(t) = (j−k)/(j−i) + [(k−i)/(j−i)] t.

Here all denominators and both coefficients are nonzero since indices are 0,…,3 and p>7. The two roots are distinct and nonzero: their equality would imply equality of the two k's (the displayed projective ratio is injective); also L_k(1)=1. Conversely each x,t with t≠1 determines a unique ordered AP at the specified slots, and t=0 is excluded. Let Ω be t∈G with t≠1 and both L's nonzero. If I is the indicator of the *other* pair, the fixed term of E is exactly

    C = Σ_{x∈G,t∈Ω} g(x)g(xt) I(xL_u(t)) I(xL_v(t)).               (4)

Write g=g₀+g_⊥, g₀ its mean. Replacing g(xt) by g₀ contributes in absolute value at most d₀n, since |g₀|≤d₀/n, the two indicators are bounded by one, and Σ|g|≤n. For the other piece expand the two I functions into multiplicative characters ξ,η. For each expansion term the summand on x is g(x)(ξη)(x) times a convolution on g_⊥, with kernel 1_Ω(t) ξ(L_u(t))η(L_v(t)) acting by x→xt. Multiplicative characters diagonalize this operator, so its ℓ² bound on the mean-zero subspace is the largest modulus of

    Σ_{t∈Ω} ψ(t) ξ(L_u(t))η(L_v(t))

over nonprincipal ψ. Use the classical multiplicative [Weil bound](https://pmc.ncbi.nlm.nih.gov/articles/PMC1079093/) in the standard polynomial form (also Lidl–Niederreiter, *Finite Fields*, Theorem 5.41): for a nonprincipal character of order d and a polynomial not a d-th power up to a nonzero constant, with r distinct roots, the complete sum has absolute value at most (r−1)sqrt(p). Express ψ,ξ,η as powers of one character of order n, choosing exponents between 0 and n−1. The exponent at t=0 is nonzero from ψ, and the other two roots do not coincide with it. Thus the polynomial is not an n-th power up to scalar, and at most three roots have nonzero exponent. The exclusion of t=0 already costs zero. At most the two L-roots with trivial exponents and the separately excluded t=1 cost additional unit terms. Hence the kernel bound is 2sqrt(p)+3≤4sqrt(p). Throughout, zero arguments are excluded before expanding; a trivial exponent does not by itself enforce an excluded root.

Multiplying g by ξη preserves its ℓ² norm. Cauchy–Schwarz and Parseval on the finite multiplicative group, with unnormalized ℓ² norms, now yield

    |C| ≤ 4 n L² sqrt(p) + d₀n.

This is a **summed operator bound**. It does not assert pointwise decorrelation for arbitrary signs. There are six split type patterns and two terms each, so

    E ≤ n (48 L² sqrt(p)+12d₀).                                  (5)

For T with the first pattern, write the base point as a=th, h∈G. For each h sum over t after excluding t=−j, j=0,…,6. The all-principal term in the seven multiplicative expansions is (p−7)α^4β^3, since pattern 0011001 has four A and three B entries. A different term has at least one exponent nonzero modulo n at one of the seven distinct roots, so the complete Weil bound is at most 6sqrt(p); removing the roots at trivial exponents costs at most six. For p>7 this gives at most 9sqrt(p). Summing the absolute coefficients gives at most L^7. Thus

    T ≥ n [(p−7)α^4β^3 − 9L^7 sqrt(p)].                           (6)

Combine (3), (5), (6) to get (1). Since L≥1, d₀≤2 and p>7 prime (hence p≥11), the sum of 9 L^7 sqrt(p), 120 L² sqrt(p), and 30 d₀ is at most 150 L^7 sqrt(p), as asserted.

## 4. Explicit arbitrary splitting of the two quadratic cosets

Assume the nonzero quadratic cosets are A and B (in either assignment). They have size n/2 and the within-pair signs are arbitrary subject only to the original almost-equinumerous condition. Let χ be the quadratic character. The two pair indicators for nonzero arguments are (1±χ)/2. Their ℓ¹ norms are one.

**Seven-mode count with the exact forest.** For s_j=χ(x_j), the four acceptable merged type patterns (identifying χ signs with bits in either way) are exactly those satisfying

    s_0=s_4, s_1=s_5, s_2=s_6, s_0=−s_2, s_1=−s_3.

They are tested by (1+s_0s_4)(1+s_1s_5)(1+s_2s_6)(1−s_0s_2)(1−s_1s_3)/32. Its five edges form the paths 4–0–2–6 and 5–1–3. Choosing any subset of the five edges, all even exponents cancel at the **nonzero** positions; the residual exponent set is even on each path, and conversely every such pair of even subsets occurs exactly once (injectivity of the edge-boundary map on a forest). There are 1,9,19,3 subsets of total degree 0,2,4,6 respectively, by (1+6z²+z⁴)(1+3z²). Each nonempty term is ±χ of the product of its selected distinct linear forms t+j. The h factors cancel since the total degree is even. The complete sum is at most (r−1)sqrt(p) for r=2,4,6. The seven-root domain still excludes all seven positions: the r active roots give zero automatically in the complete sum, and the other 7−r cost at most 7−r. Hence the two exact error numerators are

    9·1+19·3+3·5 = 81,    9·5+19·3+3·1 = 105,

and T for all four patterns satisfies T ≥ n(p−112−81 sqrt(p))/32.

**Sharper kernel terms.** In (4) the kernel is independent of x throughout the one coset supporting g, because multiplying by x changes quadratic type by a fixed sign. Its four terms have coefficient of modulus 1/4. The pure ψ term is a whole nonprincipal sum except two L-roots and t=1, so at most 3. Each of the two single-quadratic terms uses t=0 and one L-root, giving at most sqrt(p)+2 after the other root and t=1 are excluded. The double-quadratic term uses three distinct roots, giving at most 2sqrt(p)+1 after excluding t=1. The spectral bound is therefore sqrt(p)+2. For the principal component of g the actual term is (Σg)^2/n times the sum of the fixed kernel, of absolute value at most (Σg)^2. Cauchy on the remainder gives (n/2)(sqrt(p)+2) for each quadratic correlation.

For clarity, the squared sign imbalances of the two pairs altogether are at most four. If p≡1 mod 4 then each nonzero coset has even size; its two class sizes differ by 0 or 2 after removing the center, and only the pair containing the center can differ by 2. If p≡3 mod 4 both cosets have odd size, so each difference is exactly 1 in absolute value because each is at most 2. In particular the weaker individual bound four always holds. Already using that weaker bound in the twelve correlations gives E≤6n sqrt(p)+12n+48. Consequently

    10R ≥ (p−1)(p−561 sqrt(p)−1072)/32 − 120.                    (7)

For sqrt(p)≥563 the polynomial in sqrt(p) is increasing and at 563 has value 54. The integer comparisons are 563²=316969 and (316969−1)·54>3840. Thus **every almost-equinumerous four-coloring obtained by arbitrarily splitting each nonzero quadratic coset into two of the colors has a rainbow AP(4) for p≥316969**, regardless of which of the four colors is used at 0. The theorem also holds after translation of the reference center and relabeling of the two color pairs. It is not an upper bound for the general conjecture's threshold.

## 5. Fixed reflection swapping two pairs

For reflection about a center translate it to 0. Require a fixed-point-free involution σ of the four colors such that c(−x)=σ(c(x)) for x≠0. Its two 2-cycles are our pairs; the center color c(0) is **not** subject to that identity. Write F(x) for the pair label. If there is no rainbow AP(4), then F(3x)=F(x) for each x≠0: otherwise (−3x,−x,x,3x) has two opposite distinct colors from each pair. Also if F(x) differs from the center's pair and F(2x) equals the center's pair, then exactly one of the APs (−x,0,x,2x) and (x,0,−x,−2x) has its last color opposite c(0) in the center pair, giving a rainbow. Thus multiplication by 2 maps the pair outside the center to itself; bijectivity gives invariance of both pairs. F is already even. These simple AP tests require p≥5; the four terms of either true AP are distinct then. At p=3 a four-distinct-term progression is impossible, and the official large-prime target excludes that case.

Hence F is constant on multiplicative cosets of H=〈−1,2,3〉. Opposite colors have equal nonzero counts. For p=4q+3 the nonzero pair aggregates are exactly 2q and 2q+2: the center's color must be a large class and its swap partner the unique small class (subtract the one center element first). Their gcd is two, so |H| would divide two, impossible for p≥5 since 2 is neither 1 nor −1. If p=4q+1 the aggregates are both 2q: the center color is the unique large class and its swapped partner has size q. Thus |H| divides (p−1)/2, its elements are squares in the cyclic group, and in particular 2 and 3 are quadratic residues. The supplementary quadratic characters for 2 and 3 then imply p≡1 mod 24. This proves the reflection subfamily for all other primes, and (1) additionally proves it for p≡1 mod 24 whenever p>430467210000[G:H]^7. For [G:H]=2 the stronger threshold (7) applies. These proofs do not force a general coloring to be reflection-symmetric or to have small merged-type ℓ¹ norm.

## 6. Audit and exact scope

The finite audit enumerates all 128 binary words of length seven and all 512 sign assignments on the four allowed bit patterns; independently computes the forest Walsh degrees and exact integer thresholds; checks the ordered counting maps and ratio reparameterization on 50 labeled colorings; and checks 101,748 kernel modes numerically (sanity only, not used for Weil). It counts 202,998 split 4-APs and 16,052 special 7-APs; 13 reflected colorings separately check the two dilation witnesses. Finite tests are not substituted for the character-sum proof or the all-p conclusion in its stated scope.

Exact official preflight on main `a099e803edeec76dd17c4143144d4b841a5cc300`: the R3.H1 class-size evaluation is already proved. Neither exact R3.H2 proof nor further reduction exists, and exact same-leaf open PR search was empty. Potential open matches #256383 and #285480 were rechecked by changed files and R1/R2 statements; they cover the affine normalization and mod-4 sizes, not this spectral result. No same-problem personal archive found. The conclusions here are paper-only subfamilies of R3.H2 via the existing exact AP count equivalence; there is no official submission or claimed full solution.
