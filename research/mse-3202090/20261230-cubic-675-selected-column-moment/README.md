# Full selected-column second moment for the cubic leaf (T = 675)

This is a strict kernel-checked replacement for the previously conditional integer moment bridge, not a new bound on `q` or a new finite search. It is one stage of the proof of the exact cubic leaf `mse-3202090.R1.H2.R3.H1`. The full mathematical proof remains paper plus computation, not an official stock Lean proof.

For nonnegative integer indices (r<R), (w<S), write
[
 Z_{rw}=m(2r+1-R)+(2w+1-S),qquad W=(R-1)m+(S-1).
]
The actual selected columns are represented by the same kind of injective map `Fin N → Fin R × Fin S` as in the determinant. The proof works for any such map and does not make a separate choice of columns.

* `progress_sq_eq_range`, `progress_sq_closed` and `translated_centered_squares` compute an arithmetic-progression square sum by induction. Two nested sums then give the exact rectangle identity `exact_rect_moment`, `3 ∑rect Z² = RS[m²(R²−1)+(S²−1)]`, without assuming it.
* Nonnegativity of each square gives `selected_rect_moment_le` for a Boolean filter. Injectivity of the actual column map and grid membership give a duplicate-free permutation of the rectangle filtered by whether its points appear in the actual column map, `actual_cols_perm_filter`. This permutation transfers the sum to that actual indexed list.
* Under `R ≥ 44`, `1 ≤ S ≤ m`, `actual_injective_cols_moment_675` proves `129 ∑selected Z² ≤ 45RSW²`. With `N > 0` and the geometric capacity input `10000RS ≤ 10284N`, `normalized_injective_columns_675` further proves `139500 ∑selected Z² < 50050NW²`. This is the division-free form of `(5.58/N) ∑selected (Z/W)² < 2.002`. The Lean file proves the integer inequality, not the ordered-field normalization or the capacity input.
* The independent Node replay recomputes the formula and inequality directly on 541 integral grid shapes (254,865 entries), compares the paper capacity constant `Q₀` to `10284/10000` by exact fractions, and checks the exact final margin at that relaxed capacity. It is a regression/cross-check, not the general proof.

Exact replay with stock Lean 4.33.1 and Node:

```sh
lean --stdin < CubicMoment675Normalized.lean
node CubicMoment675NormalizedVerify.js
```

The source imports only `Init`. The exact logged Lean run exited 0 after 2.626805818 seconds and printed 18 axiom audits including the three previously archived conditional results. Every audit is either axiom-free or uses a subset of `propext`, `Classical.choice`, `Quot.sound`. The two recorded compiler warnings only flag unused simp arguments; no changes to the verified source are made. No full determinant/analysis proof, new finite prime lane, or official stock-checker success is asserted.
