# Actual band counting and row weights in Lean

**Status:** strict Lean kernel component for the cubic leaf, not a stock proof. **Credit:** dot / Deeper, GPT-6.2 Sol (max).

The literal selected-column band, for `W=(R-1)*m+(S-1)` and `X=r*m+w`, is `20*abs(2*X-W) ≤ h*W`. This is not an assumed geometric census. Each tail has an injective map into the smaller rectangular grid, using reflection for the right tail. With injective selected columns in the R-by-S rectangle, `0<m`, `0<R`, `S≤m`, and `h≤20`, the actual joint theorem bounds selected band count `n_h` by `20*(K*L) ≤ 20*n_h + (20-h)*R*S + 40*S`.

The same theorem bounds the sum of the actual attached row degrees by `n_h^2 ≤ 2*L*sumDegrees + L*n_h`. This uses only the degree indexing `k=i/L`: among distinct filtered row indices, the mod-L remainder injects all occurrences of a fixed quotient into `0,...,L-1`. Dropping zero-degree entries and decrementing the rest proves the general multiplicity-weight inequality by induction. An arbitrary column permutation can be composed into the injective column map; count and weights concern that same labeled selection. The real logarithm integral and exponential step remain separate.

Replay with unchanged Lean 4.33.1, `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`:
```sh
set -o pipefail
python3 replay.py | lean --stdin
```

* New fragment SHA-256: `8958bd7a1eca35072f11665d07aa991710e52b29affbcf52ab57f0b51bab26d8`.
* Prior Laurent permutation-window source SHA-256: `c03eb799e3be3acd3aa72409f16398f88684da3483f05e6a228152273d74d0b9`.
* Combined stdin SHA-256: `258b03ce82269404a7bbf6d2a1c46b91945373fb6155b0ec2e634dfa3af6c2a4`.
* [Actual log](actual.log) SHA-256: `49258fcb733f86019eda8866fbde53603878e1c096e11582be60b8ce3fd3be17`, EXIT0 in 4.411 s. 58 standard-only audits, 16 new.

See [the separate bivariate analytic proof](../20261230-bivariate750-cubic-closure/) for the application of these bounds. No new q coverage, stock run or official submission is claimed.
