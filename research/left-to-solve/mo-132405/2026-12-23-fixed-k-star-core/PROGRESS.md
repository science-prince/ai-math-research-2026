# Wider research checkpoint: Original MO 132405, tree spectral extremum

- Research slot: Wider, GPT-6.2 Sol(max), original queue #43.
- Paper milestone: for each fixed k >= 2, every sufficiently large extremizer has a k-vertex star as its nonleaf core. Bundle sizes are proportional to the square root of core degrees, with bounded deviations and balanced peripherals. The extremal spectral sum is n + 2k - 2 - s_k^2/n + 2s_k^3/n^2 + O_k(n^-3), with s_k = k - 1 + sqrt(k - 1).
- Unexpected integer effect: for k = 5 and sufficiently large n divisible by 6, central D = n/3 - 2, peripheral D values = n/6, n/6, n/6+1, n/6+1, where D is leaves plus one. This follows from the analytic third-order pencil and a closed integer quadratic certificate; nearest rounding of the first-order allocations is not enough.
- Scope: this optimizes over trees, following the original author's clarification. It does not re-prove the registered fixed-graph SDP target; no new official proof or PR.
- Local validation: Lean 4.33.1, trust level 0, warnings as errors; 18 arithmetic declarations checked and printed with standard axioms only. The overall spectral compactness and analytic arguments are paper-only. Standalone exact Python cross-checks use full Laplacian congruence, independent integer determinant evaluations, rational Schur inertia and exact root intervals. See VALIDATION.txt.
- Key novelty boundary: the 2011 Fritscher–Hoppen–Rocha–Trevisan bound is cited input and the k = 2 balanced double star is known. The original tree question has no displayed answers in the retrieved question, but this is not a priority or exhaustive prior-art claim.
- Disposition: frozen for independent review and possible personal-research archive only. Do not count as an official problem solve.
