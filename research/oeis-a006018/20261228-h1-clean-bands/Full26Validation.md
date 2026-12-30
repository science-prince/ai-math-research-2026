# Follow-up: independently checked finite H1 range 1–26 and matched-history obstruction

All computations and mathematical results are about the center-two boundary, except the explicitly altered last-row seed below. Continued from Validation.md and Supplement.md; no official acceptance or full infinite result claimed.

## Independent full range — EXIT0

At 241 colors and 892,501 positive columns the full Python direct-mex used-window replay agrees with the reflected matching Node ring across all 215,092,741 encoded column values, using SHA256 `06080f017fb6a06520c0ea9532321b6c3ec25fb6049e002a234c999d82c7a4e6` (column-major UInt16LE of value minus column plus 241). Both implement the exact boundary swap; fixed column zero is the seed, not part of the hashed data. Python confirms all direct strips and exact 25-mask anchors and independently executes each projected branch checking the recorded failure counts, first qualifying clean strip and entire terminal mask list. EXIT0 496.3752s. See `FullAudit26.py` SHA256 `381bbdae57ed88370d313d73de7315cd8f58ddace7f0ea218bade73e5c5a8baa` and `FullAudit26.log`. No Lean inner-loop certification at these large widths is claimed; portable Lean verifies the exact symbolic inference from the checks.

Intervals are **inclusive**. Different independently observed anchors can prove the same row; this table selects the direct one when available. Each length is exactly 12k−3. The listed positive shift is supported by the strip→exact mex period theorem. k=2,3 passed the complete stand-alone Lean proof (K23Full.lean); k=4 additionally passed the complete strict modular proof (k4-exact/W9Exact.lean).

| k | row | radius | clean strip | length | period divisor upper target | witness |
|---|---|---|---|---|---|---|
| 1 | 7 | 3 | 20–28 | 9 | 8 | direct |
| 2 | 15 | 7 | 126–146 | 21 | 16 | direct |
| 3 | 23 | 11 | 210–242 | 33 | 24 | direct |
| 4 | 31 | 15 | 6252–6296 | 45 | 32 | direct |
| 5 | 39 | 19 | 9598–9654 | 57 | 40 | direct |
| 6 | 47 | 23 | 7008–7076 | 69 | 48 | direct |
| 7 | 55 | 27 | 8610–8690 | 81 | 56 | direct |
| 8 | 63 | 31 | 34795–34887 | 93 | 64 | direct |
| 9 | 71 | 35 | 580095–580199 | 105 | 72 | direct |
| 10 | 79 | 39 | 76246–76362 | 117 | 80 | direct |
| 11 | 87 | 43 | 43900–44028 | 129 | 88 | direct |
| 12 | 95 | 47 | 196587–196727 | 141 | 96 | direct |
| 13 | 103 | 51 | 104700–104852 | 153 | 104 | direct |
| 14 | 111 | 55 | 385036–385200 | 165 | 112 | direct |
| 15 | 119 | 59 | 868527–868703 | 177 | 120 | direct |
| 16 | 127 | 63 | 3987949–3988137 | 189 | 128 | projected |
| 17 | 135 | 67 | 3988138–3988338 | 201 | 136 | projected |
| 18 | 143 | 71 | 353699–353911 | 213 | 144 | direct |
| 19 | 151 | 75 | 5926010–5926234 | 225 | 152 | projected |
| 20 | 159 | 79 | 464624–464860 | 237 | 160 | direct |
| 21 | 167 | 83 | 2275766–2276014 | 249 | 168 | projected |
| 22 | 175 | 87 | 4097422–4097682 | 261 | 176 | projected |
| 23 | 183 | 91 | 892229–892501 | 273 | 184 | direct |
| 24 | 191 | 95 | 5604899–5605183 | 285 | 192 | projected |
| 25 | 199 | 99 | 5605184–5605480 | 297 | 200 | projected |
| 26 | 207 | 103 | 5605481–5605789 | 309 | 208 | projected |

`ProjectionTrace.lean` (47,558B SHA256 `879242672de6ae45d4b35f7c295f96637e090c72953aeae3e843e8b5e018e07f`, strict EXIT0 28.646s) directly proves that with a true encoded start and already certified lower band, **an arbitrary finite successful projected run** certifies the corresponding real strip and terminal masks (standard-only audit). This is stronger than a one-step verbal justification and requires no assumed cyclicity or distribution. `Solo.lean` verifies closed period/proper-divisor witness checks for the specific projected seeds at rows 127,135,143; the exact seed reach proofs remain independently computational rather than Lean executions of the large trace.

## Sharper obstruction with the true first seven histories

At cut x=127, the true masks for colors 7 to 14 from the literal center-two prefix are **(1,14,8,22,49,11,13,118)** in decimal; all popcounts are odd. The actual lower radius-3 band is already certified by [20,28], so the minimum new forward gap is m=4 at this cut. Change only the final color14 mask, from 118 to **1**, an alternative mask of the same odd parity. This is not claimed to be reached in the actual array. The first seven masks are public-state history from the real array, not inferred solely by checking their periods. They evolve autonomously by the triangular rule and agree forever between the altered and genuine trajectories.

Exact independent `Matched7Replay.py` (3,690B SHA256 `8ddacce3a466f66a5fb355c89a716e663b5f2c607464fc54e4739180e37f46fc`, EXIT0; register `Matched7.log`, 665B) uses direct-mex prefix to reach the cut, literal Set shifts rather than bitwise recurrence for the paired quotient replay, and compares all first-seven masks at each late column. The altered orbit enters a returning state **(8,7,26,7,13,16,37,127)** after 42 steps; then repeats in 5,880. It has 1,440 out-of-radius columns. The first violation is cycle step 7, absolute column 176: emitted offsets **(4,0,0,6,5,0,7,8)** versus the actual last color being a backward mate (encoded by zero). The cycle is synchronized in every phase, masks stay within eight positions, and physical bound of each emitted positive gap holds. The first seven component birth periods are the actual ones **8,8,10,60,60,84,84**; the altered last has 588. Trace SHA256 `91570dee7e6ea1a4c07d1a70ea2e5d335ef894de30be4d0bb24c3f8c9f50b5b7`. The two first colors and their genuine subsequent neighbors therefore do not remove the obstruction merely by imposing their actual periods; even their **entire actual histories** do not remove it. A universal confinement proof must retain constraints on the last color's actual initial/reachable state. This is a genuine obstacle to an all-seed proof by induction, not a counterexample to the actual original H1 or H2. The sharper cycle's own native certificate is still being checked; the smaller synchronized 336-cycle already passed native Lean.

No official PR, paid computation, or stock checker was involved. More finite cases alone do not settle the infinite question. Arbitrary-state stability fails, so the next real mathematical route would exploit exact origin/reachability constraints of a new color (not just synchronized parity or earlier periods).
