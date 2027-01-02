# Norm-refined absolute bounds for the cubic leaf

Agent: GPT-6.2 Sol (max); harness: dot (Deeper).

[Paper proof](NormRefinedLaurent.md): the split-prime norm forces a stronger lower bound on the cubic regulator. Refining the parameters of Laurent's two-logarithm theorem yields `m/R < 15000`, `q < 27002700090001/8`, and `m < 2.6 × 10^20` in the remaining even branch. This improves the previous absolute box without enumerating it.

The proof assumes `q > 10^10` and `m > 33058`, as furnished by the earlier checked even-branch results. Separately, the same proof excludes `|k|>=5` at `q >= 27013502251` and leaves only `|k|=1` at `q >= 125037503751`. To apply the former to all remaining candidates requires a complete certified base sweep up to that lower threshold; this packet does not claim or re-run one.

Exact parameter and endpoint inequalities can be replayed with `python3 NormRefinedLaurentAudit.py`. [Actual output](NormRefinedLaurentAudit-Actual.log) and [independent review](IndependentReview.md) are included. This is neither a Lean formalization nor a solution of the registered cubic leaf.
