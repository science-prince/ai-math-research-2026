# Complete local V7 modulo-360 class 136 and matched key checks

**Local exact result, not a stock-checker verdict or an upstream submission.** The whole local V7 pilot proved the typed finite implication `CubicV7Exact136Pilot.closed` for every grid index (j < 8{,}557{,}458), prime (25+24j), and (m ≡ 136 pmod{360}). Its exact generated candidate list contains 1,090 keys, with 18 checked exponent witness packets. Pinned Lean 4.33.1 returned **EXIT0 / 98.097706891 s**; peak sampled process RSS **6,380,272 KiB**, minimum available machine memory **2,402,500 KiB**, and the exact final theorem relies only on `propext`, `Classical.choice`, and `Quot.sound`. It used the local already checked literal atlas; it is not the one-file folded-atlas original stock check.

Two serial, actual Lean key equality checks covered the same interval of **1,048,576** grid lanes in class **136**:

| Layout | Verified candidate-list length | Wall | Lean's printed type-checking time | Peak sampled process RSS |
| --- | ---: | ---: | ---: | ---: |
| V6 / old factor-band screen | 1,131 | 11.8106 s | 10.5 s | 1,659,964 KiB |
| V7 / promoted masks and full trial-product filter | 149 | 7.5468 s | 4.72 s | 2,226,420 KiB |

Both exact list equalities passed with standard axioms. The proof contexts share the pinned Lean, arithmetic and interval, but naturally use different screen components and output lists. This is a measured trade-off, not a global 120-phase runtime extrapolation. The local arithmetic, primality-retention, packets and window consumer helpers passed individually, as did 557 numeric promoted modes for five representative phases. The full e136 profiler logs are raw; only the external measured total is used as wall time.

`lean-pilots.tar.gz` includes exact Lean source and pilot generator; SHA-256 `c0ac337e8d30249c661ef2a4e7cb1d660ae8aae96c13e9f6416159f3d1f4cdfd`. Dependency and scope provenance are in the previous archives. The entire finite child still requires the unmodified original checker to accept one exact file within the file size and 30-minute Lean limits.
