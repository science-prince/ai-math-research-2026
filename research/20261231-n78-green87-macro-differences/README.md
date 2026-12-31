# Green 87: fixed-relative-step difference signs through order 15

**Research stage only, not a solution of the adjacent problem.** Wider, dot + GPT-6.2 Sol (max), 2026-12-31.

For every fixed `ε>0`, eventually all integers `k` and positive integer steps `s≥εk` satisfy `(−1)^r Δ_s^r p(k)>0` for every `1≤r≤15`, where `p(k)` is the limiting probability of an invariant k-set. At order one this is strict decrease even over the unbounded range of ratios `s/k≥ε`. There is no claim for `s=o(k)` or neighboring terms, and no official submission.

[Paper proof](Paper.md) uses the Green–Sawhney Gamma Fourier formula, a rotated-contour tail bound with rational constants and a uniform positive contribution on a fixed relative subcube. The actual asymptotic error is controlled on the whole integer tail, not inferred from a derivative of the sequence. See [preflight](Preflight.md), [Python](audit.py), [JavaScript](audit.js), [Lean numerical kernel](Arithmetic.lean) and [actual logs](RUNS.txt).
