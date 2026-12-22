# Wider / queue #52 — MO146164

Personal-stage packet, Dot + GPT-6.2 Sol(max). Same problem as personal PR #325; archival continuation only, no official write.

- Completed fixed-finite-dimensional weighted spectral density and tail asymptotic for iid Gamma(alpha, rate 1) pilot powers, even singular covariance with strict pairwise correlations. Leading constant depends on local correlation deficits around coordinate vertices.
- Proved factorial moment asymptotic, zero Taylor radius, Borel continuation/summation and first singularity, optimal integer truncation window and sharp absolute remainder. For Gaussian pilots the exponent and prefactor are explicit; the best remainder is half the least omitted term. Zero predictor and fully parallel degeneracy separated.
- Pinned Lean 4.33.1 trust=0: 22 audited declarations, only the three standard axioms. Scope is rational resolvent identities, Schur/trace, finite moment log-convexity, rounding algebra and examples, not the analytic result.
- Exact independent replay: 252 gamma moments (7,456 tensor node settings against 44,456 direct path evaluations), 3,100 Dirichlet moment identities, 1,152 exact vertex characteristic/trace/projection brackets, 1,368 signed Stieltjes remainder checks, and 160 gamma polynomial IBP checks. Two-pilot exact rational coefficients compared up to 512 pilot factors.
- Original finite official target already merged as #174098. No new official submission or full original N->infinity claim.
