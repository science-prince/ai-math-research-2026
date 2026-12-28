# Least additive periods for H1 cases k=15–26

Exact starting masks are already confirmed independently by FullAudit26.py and the reflected/branch computations. At the cut, all lie below `2^(4k)`, so the first color's own mask never obstructs a birth at gap `4k`. The state stays inside the box (shift, insert bit `4k−1` only when the outgoing bit is zero). From the projection theorem, the actual row's rise/close indicator is the resulting birth sequence. This is a conditional native certificate from a specified concrete seed; the large absolute seed reach is exact two-implementation computation, not executed in Lean.

`Solo15to26.lean` checks the box bound, return after `8k`, and every maximal proper-divisor anti-shift. Strict native Lean 4.33.1 `--trust=0 -DwarningAsError=true -j1 -M2300 --stdin` EXIT0 2.608s. All 12 theorem audits depend only on `propext`. SHA256 `156630179208bf4260662bb0eee6b541e5029da3d2c2c91a1e8dfafd48160e0f`.

| k | row | cut | exact mask (hex) | least period | (shift, witness offset) |
|--:|--:|--:|:--|--:|:--|
| 15 | 119 | 868704 | `882000010378505` | 120 | (60, 0), (40, 0), (24, 0) |
| 16 | 127 | 3988138 | `c883000000040b27` | 128 | (64, 0) |
| 17 | 135 | 3988339 | `100008032e25b3b` | 136 | (68, 0), (8, 5) |
| 18 | 143 | 353912 | `ec89b00017ab868aaf` | 144 | (72, 0), (48, 0) |
| 19 | 151 | 5926235 | `30043b4ca8b1a767f7` | 152 | (76, 0), (8, 4) |
| 20 | 159 | 464861 | `1dcb80cae9bef` | 160 | (80, 0), (32, 0) |
| 21 | 167 | 2276015 | `ffedb59fa888410000004` | 168 | (84, 0), (56, 0), (24, 2) |
| 22 | 175 | 4097683 | `865106a2c57b9b7` | 176 | (88, 0), (16, 5) |
| 23 | 183 | 892502 | `df4909bc490004000000046` | 184 | (92, 0), (8, 1) |
| 24 | 191 | 5605184 | `ffffffe17d934b7ea2244914` | 192 | (96, 0), (64, 0) |
| 25 | 199 | 5605481 | `f258a0000000000000302fc7e` | 200 | (100, 0), (40, 1) |
| 26 | 207 | 5605790 | `4ac81cbfffffffffffffff5e8a` | 208 | (104, 0), (16, 0) |

Justification of leastness: any additive period induces a period of the rise/close indicator on the tail. If two shifts are periods on a one-sided tail, subtract the smaller from the larger (using periodicity at the shifted argument) and iterate the Euclidean algorithm. Thus a smaller positive period gives a proper divisor of `8k`, and then gives some maximal proper divisor shift of `8k`. Every such shift is excluded by a witness which recurs arbitrarily late. This combines with the positive `8k` period from the finite band. Exact k=16–18 leastness witnesses were already in the earlier Solo.lean, so this extends that set by 9, not 12.

No infinite-range or official acceptance claim.
