# Finset Euler-prefix product lemma, strict Lean verified

`WiderRankWheelProductV1.tail_euler_from_product` is a reusable exact lower-bound theorem. Given a finite set of actual factors and a finite set of candidate factors at/below a boundary c, require that every actual factor below c lies in the candidate set, the actual factor product divides a positive integer F, and F is strictly less than c times the product of the candidates. The actual large-factor Euler product is then at least the candidate prefix Euler product.

The proof cancels the common factors conceptually, bounding missing candidate factors above by c and actual outside factors below by c. If there were more outside factors than missing ones, the product divisibility budget would fail. The same count inequality reverses powers of the rational weight 1−1/c; monotonicity bounds each factor. This avoids constructing an ordered list or using any additional axiom.

Lean 4.33.1, trust 0, one CPU, EXIT 0 in 6.9522 seconds and peak RSS 2,178,100 KiB, no guard or diagnostics. All six exact axiom audits have only propext, Classical.choice and Quot.sound. .olean 132,056 B, SHA-256 adc7bd92987bbabf85136ed488431a8406e5d692a09a4d95a175dc2cb972fb01. The artifact archive contains source and text receipts, not the compiled object.

The separate exact arithmetic scan resolved 14 comparisons via this route, including 4 true residual markers. This lemma does not by itself verify their input hypotheses in Lean, add a strict Fibonacci case, or give a stock/official verdict. The current next concrete target is n = 18,151, outside the contiguous local coverage.
