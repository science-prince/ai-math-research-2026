# 645³ quantile capacity: improved paper cutoff

[Proof and all inherited hypotheses](Quantile645.md). For the exact
even prime cubic equation the new paper bound is **q < 268,336,125**,
not the old (675^3) paper bound. The new doubled-row inequality
is (S\left|\sum(2l-5)r\right|\le9KRS-19K^2). Its use for the
same selected determinant columns removes 1,633,782 q-grid slots.

Two independent local exact arithmetic replays actually exited 0:
[Python](Quantile645Verify.py.actual.log) uses the atanh series,
[Node](Quantile645Verify.js.actual.log) uses a different positive
logarithm series and checks 4,661 little synthetic capacity cases.
The strictly separated final scalars have gap
(155561/40000000 = .003889025). Reproduce with
`python3 Quantile645Verify.py` and `node Quantile645Verify.js`.

Paper arithmetic only. No new q sweep, external compute, complete
Lean finite range, 645 analytic Lean theorem, or official submission.
The frozen 750 Mathlib work is independent; its successful Young
product module does not certify the new 645 route.
