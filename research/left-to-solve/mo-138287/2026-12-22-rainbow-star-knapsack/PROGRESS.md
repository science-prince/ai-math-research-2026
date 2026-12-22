# PROGRESS — original #37 MO-138287

- 22 December 2026: Wide rotation independently verified the published scope, prior personal #303 and earlier in-team audit, and the #240521 issue plus eventual-periodicity comment. No duplicate original solution counted.
- New result: a multiset continuation decomposes into reusable rainbow stars and at most one singleton per initially ready vertex. This changes the exact finite-k algorithm from an exponential independent-set-state DP to a one-dimensional knapsack.
- New explicit asymptotics: for maximizing star size s, D=1+max degree, a=initially ready vertices and g=gcd of zero-loss star sizes, exact total M(k)-k*lambda has period g for all k>=a+(s-1)*D. Residue padding and exact huge-k evaluation now available.
- Validation: 41 strict Lean theorem audits, 1,100 labeled graphs / 104,010 exact score cells, 9,048 profiles, plus 524 nonempty independent prefix states / 40,204 score cells / 17,803 profiles, and 107 independent huge-k max-plus powers. All pass.
- Ready for personal archival, not ready for an official proof submission. No external changes.
