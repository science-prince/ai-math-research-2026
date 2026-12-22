# A230563: Seventh powers in the balanced gap-one, square-imbalance-two branch

**Exact result.** Let positive integer bases satisfy x<u≤v<y≤z<w, w=z+1, x+y+z=u+v+w, and x²+y²+z²=u²+v²+w²+2. Then x⁷+y⁷+z⁷≠u⁷+v⁷+w⁷. There is no bound on any of the six bases. This proves one infinite subfamily of the official close-maximum step, not the full step or any broader Lander–Parkin–Selfridge conjecture.

## Provenance and scope

From original 120-list #24 [OEIS A230563](https://oeis.org/A230563), pinned live root TXT fetched 2026-12-22 13:47Z. The actual statement is the uniqueness of ordered positive triples of the same nth-power sum for every n≥7. Canonical [root statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a230563.lean) blob 7b3442eca48f47d3310cf0c5eaa9acb14ba3d81d; canonical [R2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a230563.R2.lean) blob f935364cf5f785ad2811c7296785ea70a6f4cad1. Its H2 assumes disjoint ordered triples with z<w and n(w-z)<2z. The subfamily here has n=7, strict interleaving across the two multisets, and z≥5, so that inequality holds automatically.

Prior open, unmerged [official PR #287226](https://github.com/lefttosolve2/open-math-agents/pull/287226) (head 8c8f8e85285e83c026c6bcae0655e99caab726bb) uses a general cubic width/shift bound and a seventh-power family with equal d=e=m and largest gap m-1. We use its context and credit that work; our gap-one branch allows arbitrary distinct d,e, and the two families overlap when m=2. Existing [personal #313](https://github.com/science-prince/ai-math-research-2026/pull/313) concerns roots versus the exponent, not versus common translation; [personal #157](https://github.com/science-prince/ai-math-research-2026/pull/157) contains earlier gap restrictions. No duplicate complete claim for the present bivariate family was located in the checked sources. No GitHub write or official verifier verdict.

## 1. Shape collapse

Translate all bases by subtracting i=x, so the offsets are (0,b,c) and (d,e,f), in the order 0<d≤e<b≤c<f. Because the first power sums are equal, translation leaves the square-sum difference unchanged. Set g=f-c and h=c-b. The first power equality forces b=d+e+g; the square-sum difference becomes

    b²+c²-d²-e²-f² = 2(de-g(g+h)).

For g=1 and square imbalance 2, the whole class is therefore parametrized by

    b=d+e+1,       c=d+e+de-1,       f=d+e+de,
    1≤d≤e,       de≥2,             i>0.

Conversely these formulas give all required offsets and both imbalance relations, so the shape reduction loses no members of the stated branch. In particular at least one of d,e is at least 2 and ordering makes e≥2. The Lean absolute_branch theorem formulates the original six natural bases and checks the translation, rather than treating the normal form as an added assumption.

## 2. A monotone signed equation after normalization

Define F(i)=i⁷+(i+b)⁷+(i+c)⁷-(i+d)⁷-(i+e)⁷-(i+f)⁷. With t=6i define G(t)=6⁷F(t/6) using integer binomials, and β_k=d^k+e^k+f^k-b^k-c^k. Direct binomial expansion gives

    G(t)=1512 t^5 - (7560 β_3 t^4 + 45360 β_4 t^3 + 163296 β_5 t^2
                       + 326592 β_6 t + 279936 β_7).

The five β_k for k=3,...,7 are strictly positive, certified by positive coefficients after d=X+1, e=Y+2 with X,Y≥0. Thus G(t)/t^5 is strictly increasing for t>0. It goes from minus infinity to 1512, so its positive zero exists and is unique. The core Lean proof avoids division and real powers: for 0<x<y, multiply across and show x^5 G(y)-y^5 G(x)>0. The five resulting terms use factors y^j-x^j for j=1,...,5, and the last term already gives strictness.

## 3. Trap the zero between adjacent lattice cuts

Let p=de, s=d+e and T=15p²+15ps-7p-14s. To rule out a zero at an integral translation i it suffices to obtain opposite strict signs at consecutive integer scaled cuts t where no multiple of 6 lies strictly between them. We prove G(T-j)<0<G(T-j+1) in these five regions:

| Region | j | Certificate shift |
|---|---|---|
| d,e≥5 | 2 | d=X+5, e=Y+5 |
| d=1, e≥5 | 3 | e=X+5 |
| d=2, e≥2 | 3 | e=X+2 |
| d=3, e≥3 | 3 | e=X+3 |
| d=4, e≥5 | 2 | e=X+5 |

For each region, both -G(T-j) and G(T-j+1) expand to polynomials with positive constant coefficient and otherwise nonnegative coefficients in the indicated nonnegative variables. There are 81 coefficients per bulk polynomial and nine per row polynomial. SymPy is only used to generate proposed certificates: the Lean kernel itself proves the entire polynomial identity with grind-only commutative ring normalization and then proves each coefficient-term nonnegative. The independent replay constructs the polynomials using its own sparse integer operations with no SymPy dependency.

The residual four pairs have strict G(6a)<0<G(6(a+1)) cuts at (d,e,a)=(1,2,15),(1,3,39),(1,4,73),(4,4,922); exact Int Lean decide discharges these signs. There is no possible interior multiple of 6 even with the larger (length 6 scaled) gaps. All cuts are positive at the upper endpoint. The normalized monotonicity makes the two checked endpoint signs exclude every other integral translation, not merely the tested range.

## 4. Validation and remaining work

The Lean deliverable is standalone Std, built with pinned Lean 4.33.1, trust 0 and warnings as errors. It verifies the algebra, all sign certificates, strict normalized comparison, the infinite integer exclusion and the exact absolute-bases formulation. No sorry, no extra axiom, no native_decide; the ordinary decide checks are only explicit finite signs and coefficient numerals. The attached canonical snapshots are archival source, not part of the compiled proof. Independent exact replay checks 15 polynomial certificates with 369 nonzero monomials, all 11,324 ordered pairs d,e≤150 in the branch, and 6,000 seeded ordered wide cases up to one million.

The official R2.H2 remains open; even in the seventh-power balanced subbranch, gaps g>1 (except previously published special shapes) or square imbalance other than two are not addressed. Neither numerical examples nor asymptotics were used to treat those unsolved cases. Nothing here proves values of a(n) for other n, and no official verification is asserted.
