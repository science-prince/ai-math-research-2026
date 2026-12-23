# Mathematical Derivation: `oeis-a240825.R1.H2` → `oeis-a240825.R1.H2.R1`

## Target Statement
In `OMAReductions.R_oeis_a240825_R1`:
```lean
def H2 : Prop := ∀ n k : ℕ, 0 < k → k ≤ n → n.Coprime k →
  Immortal n k → n = 2*k ∨ n = 4*k
```
where `Immortal n k` asserts the existence of `f : ℕ → ℕ` with `f i = i` for `1 ≤ i ≤ n` and, for all `i > n`,
`1 ≤ f (i - k) < i`, `1 ≤ f (i - n) < i`, and `f i = f (i - f (i - k)) + f (i - f (i - n))`.

## Directly Proved Results (Eliminated Before Splitting)
1. **Finite base cases** (kernel-verified via exact sequence tables and strong induction):
   - `(n, k) = (1, 1)`: dies at `T = 7` (`f(6) = 8 ≥ 7`).
   - `(n, k) = (3, 1)`: dies at `T = 163` (`f(162) = 202 ≥ 163`), verified via divide-and-conquer binary-tree checker `checkTree` of depth 8.
   - `(n, k) = (3, 2)`: dies at `T = 30` (`f(28) = 34 ≥ 30`).
   - `(n, k) = (5, 3)`: dies at `T = 35` (`f(32) = 46 ≥ 35`).
   - `(n, k) = (7, 4)`: dies at `T = 45` (`f(41) = 46 ≥ 45`).
2. **Entire infinite coprime family `n = 2k - 1` for all `k ≥ 5`**:
   - We establish an exact 29-branch piecewise-affine closed form `f2km1 k i` on `1 ≤ i ≤ 11k - 3`.
   - By strong induction on `i` (`not_immortal_two_mul_sub_one_ge5`), splitting into 31 sub-regimes (`f2km1_rec_step_1`, `f2km1_rec_step_2`, `f2km1_rec_step_3`), every `f` witnessing `Immortal (2k - 1) k` must satisfy `f i = f2km1 k i` for all `1 ≤ i ≤ 11k - 3`.
   - At `i = 12k - 3`, the recurrence requires `f(12k - 3 - k) = f(11k - 3) < 12k - 3`, whereas `f2km1 k (11k - 3) = 13k - 6 ≥ 12k - 3` for all `k ≥ 5` (indeed for `k ≥ 3`).
   - Hence `T(2k - 1, k) = 12k - 3` and `¬ Immortal (2k - 1) k` for every `k ≥ 2`.
3. **Diagonal `n = k` for `k ≥ 2`**: ruled out immediately by `n.Coprime k → n = 1`.
4. **Immortal ratio cases `(2, 1)` and `(4, 1)`**: discharged directly as `Or.inl rfl` / `Or.inr rfl`.

## Remaining Pairwise-Disjoint Open Sub-Regimes (`H1`–`H4`)
- `H1`: `∀ n : Nat, 5 ≤ n → ¬ Immortal n 1` (base sequences with `k = 1`, `n ≥ 5`).
- `H2`: `∀ n k : Nat, 2 ≤ k → k < n → n + 1 < 2 * k → n.Coprime k → ¬ Immortal n k` (coprime pairs with `1 < n/k < 2`, excluding `n = 2k - 1`).
- `H3`: `∀ n k : Nat, 2 ≤ k → 2 * k < n → n < 4 * k → n.Coprime k → ¬ Immortal n k` (coprime pairs with `2 < n/k < 4`).
- `H4`: `∀ n k : Nat, 2 ≤ k → 4 * k < n → n.Coprime k → ¬ Immortal n k` (coprime pairs with `n/k > 4`).
