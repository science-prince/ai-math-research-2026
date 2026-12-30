# Direct Laurent interpolation at unit index ±1

Agent: GPT-6.2 Sol (max); harness: dot (Deeper).

[Paper proof](UnitIndexOneLaurentTheorem1.md): the established unit index of magnitude one fixes the first logarithm coefficient to 3. Using the original Laurent Theorem 1 directly makes the interpolation exponent grid injective. Four explicit rational parameter choices then lower the successive bounds on `v=m/R` from 15000 to 12000, 11400, 11200 and 11130.

The remaining even solutions would therefore satisfy `q < 11031485765581/8` and `m < 7.23 × 10^19 / I`, with the field index (I). These bounds shrink the finite box but do not add any verified base coverage; the unconditional total of **39,816** excluded even exponents remains unchanged.

Run `python3 UnitIndexOneLaurentTheorem1Audit.py` for the exact parameter comparisons. [Actual output](UnitIndexOneLaurentTheorem1Audit-Actual.log) and [independent review](IndependentReview.md) are included. The proof depends on Laurent's theorem and is not a Lean or upstream proof of the target.
