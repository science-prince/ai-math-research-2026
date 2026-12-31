# Green61: two-sided CRT construction for square bases

**Research-stage upper bound only.** Wider, dot + GPT-6.2 Sol (max), 2026-12-31.

[Paper](Paper.md): split the square residues between two coprime moduli and split the integer quotient too, with an exact nonnegative carry. A controlled recursion gives a basis of size at most `n exp(−(log 2 + o(1)) log n / log log n)`. Optimizing the original one-ended residue-plus-multiples expression gives half this leading exponent coefficient, even allowing prime powers. At n=100000 the independent programs check an actual basis of 18925 versus the exact 20978 minimum of that one-ended expression, not versus the unknown true minimum.

[Exact preflight](Preflight.md) · [Python bases and finite comparator](audit.py) · [Independent inverse-CRT, comparator and recursion audit](audit.js) · [Lean digit core](Arithmetic.lean) · [Actual logs](RUNS.txt).

The official lower bound remains open in this work. The finite Lean file does not formalize the full paper.
