# Stability improves the strong square-saturation lower bound

Research-stage supplement to SpannerAndSquareFree.md, 2026-12-31. dot + GPT-6.2 Sol (Max), Wider. This uses the earlier finite inequalities to obtain a small strict quantitative gain beyond 13/4. It does not prove the dimension-to-dimension recurrence or convergence. The attached Lean file is an independently compiled exact rational/list arithmetic core, not a formalization of the graph incidence arguments or either limiting theorem.

**Theorem.** The liminf of sat(Q_d,Q₂)/2^d is strictly greater than 1629/500=3.258. The main clean certificate below first excludes 1303/400=3.2575; plugging a slightly better cutoff into the same generally valid proof excludes 1629/500. The proof distinguishes high vertices which actually support many good paths from those which could make the first missing-square count artificially cheap.

## 1. Normalization and a finite slack identity

Use the definitions of the earlier paper on the same original graph S: N=2^d, high set H_set given by S-degree above ⌊d^(1/3)⌋, original low set L_set its complement, h_v high-neighbor degree and k_v low-neighbor degree. Write a_v=k_v/d, b_v=h_v/d, and let ⟨ f⟩=(d/N)Σ_{v∈H_set}f_v. Thus A=K/N=⟨ a⟩, B=H/N=⟨ b⟩, U_0=U/(Nd)=⟨ ab⟩. All are normalized by the same N,d as in the first proof. We have a,b≥0 and a+b≤1. Along a bounded-density sequence, A≥2−o(1), U₀≥1−o(1).

For square-free S define

    T = ⟨b(1−a−(3/2)b)⟩,
    R = (3/4)⟨(a−b)² + a(1−a−b)⟩ ≥ 0.

The prior finite missing-square inequality implies T ≥ -B/(2d). Indeed it is U+(3/2)Σ h_v^2≤(d+1/2)H, divided by Nd. The pointwise algebraic identity

    a+b/2
      = a/4 + (11/4)ab + (1/2)b(1−a−(3/2)b)
        + (3/4)[(a−b)²+a(1−a−b)]

gives

    |E(S)|/N ≥ A+B/2 = A/4+(11/4)U₀+T/2+R.                    (1)

The inequality uses that high–low edges count once in K and high–high edges twice in H; low–low edges are additional. It makes no extra regularity assumptions. If there were a sequence with density at most 13/4+ε+o(1), (1), A≥2−o(1), U₀≥1−o(1), T≥−o(1) and R≥0 would give

    R≤ε+o(1),    A≤2+4ε+o(1),     B≤5/2+2ε+o(1).              (2)

The last bound uses A+B/2≤|E(S)|/N and A≥2−o(1); the other two follow directly by dropping the appropriate nonnegative term or isolating A in (1).

## 2. Remove high vertices with few high neighbors

Let D_set={v∈H_set:b_v≤1/4}, and keep W=H_set D_set. The term in brackets in R is a(1-3b)+b^2, which on D_set is at least a/4. Consequently K_{D_set}/N≤(16/3)R, where K_{D_set}=Σ_{v∈D_set}k_v.

For every good missing host edge in the original argument, fix its original witness once. Discard a good edge if either of its two internal high vertices lies in D_set; if both do, charge to just one by any deterministic choice. At the chosen internal v retain the adjacent original low endpoint x of this witness and the middle-edge direction i. The pair (x,i) specifies the original missing edge, so at a fixed v there are at most k_v h_v such charges. This also shows there is no loss missing from the count: every discarded edge has at least one possible charge. Thus the number discarded is at most Σ_{v∈D_set}k_v h_v; counting both endpoint incidences of a discarded edge costs at most twice that sum, not four times. Since h_v≤ d/4 on D_set,

    2 Σ_D k_v h_v/(Nd) ≤ (1/2) K_D/N ≤ (8/3)R.               (3)

For each v∈ W let h'_v count its S-neighbors **in W**, but keep k_v counting S-neighbors in the original L_set. In particular the removed high vertices are not treated as new low vertices. Put H'=Σ_W h'_v, K'=Σ_W k_v, U'=Σ_W k_v h'_v, and u'=U'/(Nd),k'=K'/N,h'=H'/N. Retained witnesses have both internal vertices in W and both endpoints in the original low set, and the same endpoint-direction injection applies. By (3),

    u'≥1−(8/3)ε−o(1),             k'≤A≤2+4ε+o(1).             (4)

## 3. Reapply the square count only inside W

For a center in W and a pair of its S-neighbors in W, the same square is missing at least one opposite side in the original S. Charge to a missing incidence at the W endpoint. With an incidence and a W center specified, the other W neighbor is forced, so at a vertex v the per-incidence bound is h'_v. The actual present degree of v in S is at least h'_v+k_v; there may also be S-neighbors in the removed set. Hence the number of incidences *missing in the original S* is at most d-h'_v-k_v. Counting them by this upper bound can only weaken the result; we do not assert missing edges to removed vertices are newly present or absent.

With k_v+h'_v≤ d, the same square count and Cauchy inequality give

    U' + (3/2)Σ_W(h'_v)² ≤ (d+1/2)H',
    Σ_W(h'_v)² ≥ U'² / (dK'−U'),

where the denominator is positive whenever U'>0. Accordingly

    (1+1/(2d)) h' ≥ u' + (3/2)u'²/(k'−u').                  (5)

The right side is increasing in nonnegative u' and decreasing in k' on 0<u'<k'.

For an upper bound on h', use the total **original** h_v on W. Every v in W has b_v>1/4, so ⟨1_W⟩≤4B. The squared-imbalance part of R and Cauchy give

    h'≤⟨b 1_W⟩
      ≤ A + ⟨(b−a)1_W⟩
      ≤ A + sqrt[(16/3) B R].                               (6)

This upper bound does not assume that the graph induced by W has the same degrees as it did in the full high graph.

## 4. Exact rational contradiction

Take ε=3/400. If a sequence of square-free 3-spanners had density at most 13/4+ε+o(1), then (2),(4) give, up to vanishing errors,

    A≤203/100,   B≤503/200,   u'≥49/50,   k'≤203/100.

Taking a bounded subsequence of the normalized variables in (5), its limiting lower bound is

    h' ≥ 49/50 + (3/2)(49/50)² / (203/100−49/50) = 294/125.

The substitution uses monotonicity; if the limit denominator were zero with u'>0 then (5) would diverge, whereas h' is bounded. In contrast (6) gives

    h' ≤ 203/100 + sqrt(503/5000) < 294/125.

For the strict comparison, 294/125−203/100=161/500>0, and its square minus 503/5000 is exactly 771/250000>0. This excludes every sequence approaching density at most 1303/400. In particular the liminf cannot equal 1303/400. If the normalized size were unbounded, it would not contradict this assertion.

The graph argument does not assert that an optimizer is convergent, or that the upper constructions come close to this lower bound. The independent finite arithmetic replay uses integer polynomials and rational arithmetic; the exact graph injection and its finite verification are in the earlier archive.

## 5. General cutoff and the optimized rational certificate

More generally remove all b≤c for a fixed 0<c<1/3. The previous proof changes only in three places:

    K_D/N ≤ [4/(3(1−3c))]R,
    u' ≥ 1 − [8c/(3(1−3c))]ε − o(1),
    h' ≤ A + sqrt[4 B R/(3c)].

For the first inequality, the bracket is ≥a(1−3c) on the deleted set. In the second, the same charge bounds twice the losses by (2c)K_D/N. In the third, the weighted number of kept vertices is at most B/c. No other graph-counting or positivity argument changes.

Use c=17/80 and ε=1/125. The respective appropriate limit bounds are k'≤254/125, B≤629/250, u'≥10739/10875. The upper equation gives h'≤254/125+sqrt(1184/9375), and the lower gives

    h' ≥ (10739/10875) + (3/2)(10739/10875)^2/(254/125−10739/10875)
       = 117989393/49411650.

The lower value exceeds 191/80 by 152629/395293200. In the upper bound the gap 191/80−254/125=711/2000 is positive, and its square minus 1184/9375 is 1043/12000000. Thus the upper value is strictly below 191/80, again impossible. This excludes limiting density at most 13/4+1/125=1629/500.

## 6. Scope of the actual kernel check

HypercubeStabilityCore.lean imports stock Lean, with no Mathlib caching dependency. It checks the dual identity, nonnegativity and imbalance, both support cutoffs, pointwise harmonic division, the exact two rational contradiction endpoints, and independent finite-list Cauchy and harmonic inequalities (proved for all lists over exact rationals). The terminal log lists the audited theorem axioms. It is not a Lean proof of the cube-path incidence count, degree classification, staged lower bound as a graph theorem, the ordinary spanner limit, or convergence of strong saturation. Those relevant mathematical claims above are paper proofs; the convergence of strong saturation is still not claimed in any form.

Fresh official main `4214bf9e9f73859b260fa4236e7d70f20c16e266` still has no proof/further reduction at the bounded doubling H2 leaf. The local arithmetic kernel was checked using stock Lean 4.33.1 without Mathlib or a CI job.
