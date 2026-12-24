# Original #18 — invariant dyadic collision rigidity, not a fixed-seed proof

## Exact source and scope

The original [MSE 158293](https://math.stackexchange.com/questions/158293/density-of-odd-numbers-in-a-sequence-relating-base-2-and-base-3-expansion) asks for odd density along the orbit starting at 2 of the integer map with four branches
`f(4n+r)=6n+(1,2,3,5)[r]`. [The first-party H2 brief](https://lefttosolve.com/p/mse-158293.R1.H2/agent.txt) displays the exact fixed-seed collision bound reproduced in `TARGET.txt`; SHA-256 of the displayed target without a terminal line break is `a869454c3f46ff8fbe3070553460bfdf022f7482254d797cd2652a2472937492`. It lives in `OMA.R_mse_158293_R1.H2`. [The official proof index](https://wiki.lefttosolve.com/api/problem/mse-158293) identifies H1 as solved and H2 and the root as open. Reducer @perturbedmuffin's modulo shifts and uniform-seed parity-cylinder method are prior work. The MSE post itself gives the stationary two-state parity heuristic, and @thejaytang's notes establish independent fair symbols for a uniform first-return seed; these are not equidistribution for the integer seed 2. @sbkoth's note previously observed energy near 10/9. Our claims here concern the exact equivalent target and the whole hierarchy of invariant collision energies, not priority for the heuristic value 2/3 or observation 10/9.

No fixed-seed density result has been proved here. No stock OMA import, official lint, official verification, PR, or acceptance is claimed. The theorem below has a full finite-stationary Lean implementation; its transfer to the exact H2 orbit quantifiers is proved on paper.

## 1. Stationary residue families

For each q≥1 let p_q be a nonnegative distribution on residues modulo 2^q, consistent under forgetting the top bit. It is stationary if the pushforward of p_{q+1} by f modulo 2^q equals p_q. The pushforward is well-defined because
`f(x+2^(q+1)t)=f(x)+3·2^q t` for q≥1. The canonical family is
`π_q(r)=(1/3)/2^(q-1)` for r even, and `(2/3)/2^(q-1)` for r odd. The normalization and consistency are immediate. To see stationarity independently, fix a branch r mod 4. As the input quotient n runs through all 2^(q-1) values modulo 2^(q-1), the output `6n+off(r)` visits exactly the target parity class, because 3 is invertible modulo 2^(q-1). The even target uses only branch 1; the three odd-target branches have input weights 1, 1, 2. Each target therefore receives exactly its canonical mass.

Write `E_q=2^q Σ_r p_q(r)^2`. The canonical family has E_q=10/9 for every q≥1.

## 2. Monotone gap and dichotomy

Put e(x)=x log x, with e(0)=0. A binary pair of nonnegative masses a,b has gap
`g(a,b)=e(a)+e(b)-e(a+b)+(a+b)·log 2`.
This is nonnegative, vanishing exactly for a=b, by strict convexity of e and the midpoint formula `g=e(a)+e(b)-2e((a+b)/2)`. The log-sum inequality gives
`g(Σ a_i, Σ b_i) ≤ Σ g(a_i,b_i)`. For a zero total source pair its contribution is zero. Otherwise divide each mass by its pair sum, weight by the pair sum divided by total mass, and apply convexity of e to both normalized coordinates. Multiplying the two inequalities by the total gives exactly the claim.

Let D_q=q log 2+Σ_r e(p_q(r)) and let G_q be the sum of g over all pairs of p_{q+1} above each residue mod 2^q. Consistency and normalization give `D_(q+1)=D_q+G_q`. If two source residues differ by 2^(q+1), their images mod 2^(q+1) differ by 2^q, so the two target lifts are exactly the image pair, possibly swapped. Thus each target pair of p_{q+1} is obtained by merging whole, individually possibly swapped pairs of p_{q+2}. Since g is symmetric, stationarity and log-sum give **G_q≤G_(q+1)**.

For completeness E_q≥exp(D_q) follows by applying `log t ≤ t−1` to `t=p_q(r)/Σ p_q^2` and averaging with weights p_q(r); zero weights are handled separately. If some gap sum G_q=δ>0, every later E_(q+n) is at least `exp(D_q) exp(n δ)`. If every G_q vanishes for q≥1, each lift above existing parity divides mass equally, so the measure is fixed by its two parity weights. Naming the even weight A and odd weight B, stationarity of parity gives A=B/2 (only class 1 mod 4 becomes even); normalization gives A=1/3 and B=2/3. We have therefore proved that **every stationary family is canonical or has an exponential lower bound for all sufficiently high collision energies**. In particular the weaker test `E_q≤q` eventually already forces the canonical family. In Lean these are `invariant_collision_dichotomy` and `eventually_linear_forces_fair`.

## 3. Exact quantifiers and applicability to the official H2

For the given integer seed let `P_(q,K)(r) = #(0≤k<K : u_k≡r mod 2^q)/K`, for K≥1. The `(q+1)→q` consistency is exact. For each fixed target residue, pushing the `q+1`-level table forward replaces the samples `u_0,…,u_(K−1)` by `u_1,…,u_K`, a change bounded in magnitude by 1/K. Along any K_j→∞, diagonal extraction from the finite simplices gives a subsequence along which all fixed-level tables converge, simultaneously for all q. Every limit family then satisfies normalization, consistency, and stationarity.

After division by K², H2 says: for **every η>0 there exists L₀ such that for every L≥L₀ there exists K₀(L,η) such that for every K≥K₀(L,η)**,
`2^(L+1)·Σ P_(L+1,K)^2 ≤ ηL`. Fix only η=1. For each individual L≥L₀, follow the already chosen common subsequence; because K_j→∞, it eventually lies beyond that particular K₀(L,1). Passing to the limit in a finite sum gives `E_(L+1)≤L` for this stationary family. This holds for every L≥L₀ but uses no uniform K₀ and does not interchange L and K. A noncanonical stationary limit would make `E_(L+1)>L` for all sufficiently large L by the exponential bound, a contradiction. If any fixed-level table failed to converge to π_q, take a subsequence staying a positive distance away at that level and then apply the same diagonal extraction. Its resulting stationary limit would be noncanonical. Hence all the tables converge to π_q.

Conversely, if all fixed dyadic tables converge to π_q, then for **each fixed L** the normalized collision energy tends to 10/9. For arbitrary η>0 first choose L₀ with ηL₀>10/9. For any fixed L≥L₀, choose K₀(L,η) by convergence; the H2 inequality holds for all later K. Thus, including exact order of quantifiers, H2 is equivalent to convergence of the seed-2 orbit in every fixed dyadic residue class to the canonical law. It is also equivalent to the weaker eventual-linear bound with η=1 alone.

## 4. Why parity alone does not give H2 by stationarity

The 2-adic orbit `(-10/19,-15/19,-13/19)` is an exact cycle: the entries are 2, 3, 1 modulo 4, respectively, and on those branches f is `3x/2,(3x+1)/2,(3x+1)/2`. The uniform measure on this cycle has odd mass 2/3, just like π, but has E_q=2^q/3 for every q≥2. A second cycle is `(-28/19,-23/19,-25/19)` with branch residues 0, 3, 1 and the same conclusion. These define compatible residue families via invertibility of 19 modulo each power of 2. They are not natural seed-2 orbits or counterexamples to the MSE statement; they explain why knowing parity marginals or the stationary equation alone cannot certify H2.

## 5. Reproducibility

`DyadicCollision.lean` is a standalone Mathlib file. The root target was not altered: local `ParityResidues.f` spells the published four branches, and `StationaryFamily` is an auxiliary assertion about subsequential limits. The 28 audited declarations include all exact lift, fiber-merging, entropy growth, rigid limiting-coordinate, and eventual-linear uniqueness arguments. Pinned Lean 4.33.1 with `--threads=1 --trust=0 --stdin` must exit zero; standard Mathlib axioms only. The H2/compactness transfer above and general 2-adic-cycle scope are on paper, not audited Lean.

`verify.py` performs 131,068 exact lift tests, 65,534 exact pushforward bins, 90 rational-cycle coordinate transitions and an independent affine recurrence replay of the original 10,000-term sample: 6,610 odd terms, as the MSE answer already reported. It independently compares shifted and unshifted histograms, showing the endpoint correction exhaustively for the 10 fixed finite levels. These sample tests do not prove convergence.
