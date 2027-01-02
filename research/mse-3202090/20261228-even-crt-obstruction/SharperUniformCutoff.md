# A smaller uniform cubic bound on the base

2026-12-28. Paper-only strengthening of RemainderPaper.md for mse-3202090.R1.H2.R3.H1. It works for integers p>q≥3, m≥14, 3∤m, with q|(εp−1) for ε=±1 and p³−p=q^m−q. That sign condition follows for distinct primes. The conclusion is the strict inequality

    q < (20m/33)^3.

This replaces q<(2m)^3 by an almost 36-fold smaller bound in q, uniformly in m; it does not resolve unbounded m. Together with the earlier all-exponent q≤10^9 coverage it closes m≤1650 by one inequality, a subrange of the separately exact 1,358-exponent result.

## Coefficient and ratio bounds

Write R_m = rem_Y[(Y−1)^m, Y³−Y+X] with coefficient c_(i,j), j∈{0,1,2}. As in the earlier note, q^m divides R_m(εq,εp); all lower monomials have smaller weight than the leading c X^hY², h=floor((m−2)/3), r0=m−3h−2∈{0,2}, weight w*=3m−2−r0, and |c|=1 or binom(m,2)+h+1 respectively. Also q^m<p³<2q^m.

For r=m−3i−j≥0, the path with a decrement-by-two steps and i decrement-by-three steps has multiplicity at most binom(i+a,a) and binomial weight binom(m,r−2a). The condition 3i+2a+j≤m implies 2(i+a)≤m. Hence

    |c_(i,j)| ≤ ∑_(0≤a≤r/2) m^(r−2a) (m/2)^a / ((r−2a)! a!).

Set T=20m/33 and suppose t=q^(1/3)≥T. Put x=m/T=33/20, y=x²/28 (an upper bound on x²/(2m)), and let G_r be the r-th coefficient of exp(x z + y z²). Then |c_(i,j)| T^(−r) ≤ G_r. As p>q^(m/3), the tail-to-lead ratio for any term is bounded by (|c_(i,j)|/|c|)t^(w−w*)≤(T^r0/|c|)G_r T^(−(2−j)(m−1)). The normalization T^r0/|c|≤1: clear for r0=0, or from |c|≥m(m−1)/2 and m≥14 for r0=2.

## Uniform arithmetic estimates

G_0=1, G_1=x, and rG_r=xG_(r−1)+2yG_(r−2). Exact rational calculations give the following strict upper bounds:

    G_1<2, G_2<2, G_3<91/100, G_4<1/2, G_5<1/5,
    G_6<13/200, G_7<3/100, G_8<3/500, G_9<3/2000.

For r≥10 the recurrence bounds G_r by (1/5)max(G_(r−1),G_(r−2)), since x+2y<2. Pairing terms (10,11),(12,13),… bounds their total by 2 max(G_8,G_9) (1/5)/(1−1/5) <3/1000. The full sum is therefore <8.

In the Y² row, when r0=0 the tail only uses r=3,6,9,12,…, so its ratio is <91/100+13/200+3/2000+3/1000=1959/2000. When r0=2, it is bounded by the entire tail r≥5, <1/5+13/200+3/100+3/500+3/2000+3/1000=611/2000. For the j=0,1 rows together, m−1≥13 and T≥280/33>8 give additional ratio at most 8(T^(−(m−1))+T^(−2(m−1))) < 16/8^4=1/256. In both cases the total ratio is strictly <1. Thus R_m evaluated is nonzero and smaller in magnitude than twice its leading monomial.

Finally 4|c|≤T^(2+r0). For r0=0, |c|=1 and T>8; for r0=2, |c|≤m² and 4m²≤(20m/33)^4 for m≥14. As in RemainderPaper.md, the cube of twice the leading magnitude is <32|c|³ q^w*≤(4|c|)³q^w*≤q^(3m). This contradicts nonzero q^m divisibility, proving the strict bound.

The companion integer-rational Python assertions reproduce every numerical inequality; the path argument, generating-function comparison and uniform cutoff itself are mathematical paper claims, not a Lean stock validation.
