# Verification boundary and reproduction

Run `bash replay.sh /absolute/path/to/lean`. The freeze uses standalone
Lean Init and Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
The actual tool invocation used stdin, trust 0, warning-as-error and
one thread. All 38 printed axiom dependencies are standard-only
(propext and Quot.sound; no extra axiom). They verify the bilinear
determinant and pair-sum additivity that gives the cap, the exact walk
shoelace identity for symmetrical edges, parity lemmas for sign choice,
loss and the three orbit types, arithmetic behind the weighted loss
and odd-mode bound, and the optimized coefficient choices and
zero-transverse-component correction equalities. There is no end-to-end
formalization of the new geometry or any upstream official check.

The exact Python run (isolated stdlib) checked 1,597 independent
determinant/projection comparisons, 301,301 bounded integer reserve
displacements and 520 squared-radius parity catalogues (130,142
direction records). Across six radius fixtures, all 105,840
catalogued directions were retained. It used only rational values
and integers, including square-root truncation with scale 2^24
for balancing and certified length inequalities. Convexity and area
are independently checked using the hull and shoelace; the symmetrical
cap is computed both from pair determinants and a closed walk.
The rectangle parity and projection tests use different direct sums.

The all-R area inequality, Fourier comparison, actual real-length
signing, saturation, parity lower asymptotic and Hausdorff bound
are paper proofs. The finite tests neither establish a cutoff for
three omissions nor give any exact optimum, and no official verdict
is asserted.
