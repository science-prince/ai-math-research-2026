# A fourth-moment shortcut to the existing 750 cubic cutoff

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-31.
Exact context: `mse-3202090.R1.H2.R3.H1`.

This is an alternative proof of the already established paper bound
q<750³=421,875,000 for the same even, prime cubic equation. It is
**not** a new strongest paper bound (the paper 675³ bound is
smaller). The present kernel-checked analytic bound remains 840³.
The simple new polynomial estimate is designed to shorten the
Mathlib path from 840³ to 750³: no layer-cake integration, 18-step
row distribution, tangent table, or Cauchy–Schwarz is needed.

## Exact hypotheses retained

Keep the 750 constants, actual same minor and its injective columns,
and the original transport and error bounds. As in the
[earlier 750 argument](../20261230-bivariate750-cubic-closure/Bivariate750CubicClosure.md),
we have t≥750, x>6.62, m>13300, K>11100, R≥44, S<m, and
RS/N < (6·.1689)² < 1.03, where N=6K. No rank, cubic-unit,
or weighted Taylor lemma is weakened in this alternative.

Let W=(R−1)m+(S−1). For full-grid indices r,w, set

    y(r,w) = [m(2r−(R−1)) + 2w−(S−1)] / W.
    a=(R−1)m/W, b=(S−1)/W, a+b=1, 0≤b≤1/43.

Thus y=aX+bY for separately symmetric uniform one-dimensional
coordinates X,Y in [−1,1]. The fourth-moment proposition checked
below is the exact finite algebra behind this identity.

## Full-grid moments and the selected columns

For n=R−1, let D_R,j be the full one-dimensional jth moment.
Symmetry gives odd moments zero. The exact even moments are

    D_R,2=(n+2)/(3n),
    D_R,4=(n+2)(3n²+6n−4)/(15n³)
         =1/5 + 4/(5n) + 8/(15n²) − 8/(15n³).

The second moment of y is a²D_R,2+b²D_S,2 ≤ D_R,2:
the difference from the bound with D_S,2 replaced by 1 is
b[2D_R,2−b(D_R,2+1)]≥0 since D_R,2≥1/3 and b≤1/43.
For the fourth moment, symmetry makes the two odd mixed terms
zero. Since both second moments and D_S,4 are ≤1 and
D_R,4≥1/5,

    E[y⁴] = a⁴D_R,4+6a²b²D_R,2D_S,2+b⁴D_S,4
           ≤ a⁴D_R,4+6b²+b⁴ ≤ D_R,4.

For the last inequality, 1−a⁴≥b, and 6b²+b⁴≤b(6/43+1/43³)
< b/5 when b>0; equality is harmless for b=0.

For the selected distinct columns their nonnegative moment sums
cannot exceed the corresponding full-rectangle sums. Dividing by
N and using RS/N<1.03 and n≥43 gives

    M₂ < (103/100)·(15/43) = 309/860 < .36,
    M₄ < (103/100)·(1/5+4/(5·43)+8/(15·43²))
       = 625313/2773500 < .226,

where M_j is the mean over the reused selected columns.

## One square replaces distribution of the ordered columns

Fix any permutation of the selected columns and write v=|y| for
a column assigned to a row of degree k. Put U=k/(K−1).
The row multiset is exactly six copies of 0,…,K−1, hence

    mean U=1/2,
    mean (U−1/2)²=(K+1)/(12(K−1)) < 417/5000.

The ratio (sum k v²)/(sum k) is 2 mean(Uv²). Put X=U−1/2,
Y=v²−9/25. Since mean X=0 and (11X−10Y)²≥0,

    2 mean(Uv²)
      ≤ M₂ + (11/10) mean X² + (10/11) mean Y²
      = (19/55) M₂ + (10/11) M₄
        + (10/11)(81/625) + (11/10) mean X²
      < 296657/550000 < 27/50.

This form uses only a sum of squares and strict linear bounds
in the moments. There is no sorting or division by a column
entry, so zero column coordinates may be retained.

For every u≥0 and C=27/50, elementary exp convexity gives
u≤C exp(u/C−1). Apply this to u=v² in each row and multiply
the resulting inequalities raised to the corresponding
nonnegative integer k. Writing P=sum k>0 gives

    product v^(2k) ≤ C^P exp[(sum k v²)/C − P] ≤ C^P.

The elementary exp endpoint C·exp(.60)<1 follows by bounding
exp(.60)<1.82212, using terms through degree 4 and the remaining
positive series dominated by a geometric series of ratio .1
(strict by the next ratio). Therefore the same polynomial product
relative to the uniform 840 bound is <exp(−.30P).

## Terminal inequality and exact formal target

Use the same 750 bound 6.5 on the geometric/norm cost, 4.77 on
log b, and .0021 on the small terms. Because P/Z=(K−1)/K≤1,
where Z=NK/2, the polynomial contribution with the new weight
is <4.47 in the original normalized proof using the log-b
form directly. The terminal contradiction is

    .0021 + 4.47 + 6.5 = 10.9721
      < 10.980589025

with exact margin .008489025. If the existing checked 840
Mathlib lemma is reused as-is and bounds log V₀ only by
4.77·Z, keep the factor P/Z in the discount: for K>11100,
the polynomial bound <4.47003·Z still leaves margin .008459025.

The needed 840 interfaces already supply t≥750 root data,
x>6.62, m>13300, the width and factorial bound, and the same
selected minor. The t lower-bound adapter and the final
argument-debt estimate currently hard-code 840; replace those
with the exact 750 versions. The remaining new interfaces are
selected-column normalization, the ordered-field weighted
inequality and polynomial product bound. They have not yet
been type-checked in Mathlib. A 750³ Lean cutoff would reduce
the lattice from 24,695,999 to 17,578,124 slots, 7,117,875
fewer, without asserting anything new about the separate
finite Lean proof. Its current contiguous verified range
is unchanged (576 slots); no official check has been run.
