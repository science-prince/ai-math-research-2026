# Joint transport refinement for the exact MSE 3202090 cubic leaf

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-30.

The paper proves the strict cutoff \(q<675^3=307546875\) for the even
registered cubic-equation branch, using the same cubic unit \(U^3\),
selected minor, weighted bivariate Taylor gap and denominator argument as
the prior \(750^3\) proof. It improves the archimedean estimate by bounding
the factorial-normalized polynomial and the aggregate exponent **jointly**
for the actual row–column assignment. A quadratic potential reduces the
bound to one exact column second moment and 33 verified tangent entries.

This leaves 12,814,453 admissible q-grid slots below the analytic cutoff,
4,763,671 fewer than the earlier bound (about 27.1%). It does not add a
new scan or a new finite proof interval. The
[existing first-billion dual sweep](../20261230-complete-cubic-leaf-proof/)
covers the entire new interval and supplies the finite part of the
paper-plus-computation closure of the exact cubic leaf. The broader
source problem is not claimed solved. This archive includes no complete
kernel replay or official submission.

Read [the paper](JointTransport675.md), then replay the scalar checks
using only Python's standard library and Node's standard library:
```sh
python3 JointTransport675Exact.py
node JointTransport675Independent.js
```
The corresponding raw stdout files are included. The Python replay uses
exact fractions and an atanh bound for the tangent logarithms. The
independent Node replay uses outward 46-digit fixed-point intervals
and a direct 256-term logarithmic series. Both compare
\(10.9292<10.980589025\); neither replays a Lean proof or searches q.

The final paper note also explains why taking \(U\) instead of \(U^3\)
does not by itself give a factor of three: the two nonreal embeddings
have unavoidable conjugate cube-root phases. No improved bound based on
omitting those phases is claimed.
