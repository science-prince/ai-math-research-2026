# Mathematical Derivation: `oeis-a227938.R1.H2.R1`

## Target Proposition
In `OMA.R_oeis_a227938_R1`, the open tail `H2` states:
> For every $n > 1000$, $\mathrm{Nat.nth}\;\mathrm{InA227938}\;(n - 1) < 2n$,
where $m \in \mathrm{InA227938}$ iff $m = x + y + z$ ($x, y, z > 0$) with $6x-1, 6y-1, 6z-1, 6xy-1, 6xz-1, 6yz-1$ all Sophie Germain primes.

## Unconditional Structural Theorems Proved in Lean 4
1. **`isSophieGermain_five`**: $5$ is a Sophie Germain prime ($5$ and $11$ are prime), verified by kernel `decide`.
2. **`inA227938_of_sg_single`**: Fixing $x = y = 1$ collapses all 6 Sophie Germain prime conditions into the single 1-variable condition $\mathrm{IsSophieGermain}(6z - 1)$, proving $\mathrm{InA227938}(z + 2)$.
3. **`inA227938_of_sg_pair`**: Fixing $x = 1$ collapses the 6 Sophie Germain prime conditions into 3 ($6y-1, 6z-1, 6yz-1$), proving $\mathrm{InA227938}(1 + y + z)$.
4. **`infinite_inA227938_of_H1`**: Infinitude of 1-variable Sophie Germain primes of the form $6z - 1$ (`H1`) unconditionally implies $\{m \mid \mathrm{InA227938}\;m\}$ is infinite.
5. **Counting-to-`Nat.nth` Bridge (`main`)**: Using `Nat.count_monotone` and `Nat.count_nth_of_infinite`, combining `{m | InA227938 m}.Infinite` with the pure counting lower bound `H2` ($\forall n > 1000,\; n \le \mathrm{Nat.count}\;\mathrm{InA227938}\;(2n)$) proves $\mathrm{Nat.nth}\;\mathrm{InA227938}\;(n - 1) < 2n$, completely eliminating `Nat.nth`.

## Reduced Hypotheses
- **`H1`**: $\forall N,\; \exists z > N,\; \mathrm{IsSophieGermain}(6z - 1)$ (pure 1-variable Sophie Germain infinitude).
- **`H2`**: $\forall n > 1000,\; n \le \mathrm{Nat.count}\;\mathrm{InA227938}\;(2n)$ (pure counting lower bound, eliminating `Nat.nth`).
