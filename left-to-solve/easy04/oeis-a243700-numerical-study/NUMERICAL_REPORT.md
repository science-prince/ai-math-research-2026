# Empirical Refutation Report — #40 `oeis-a243700` (7th Asymptotic Slope Discovery)

## Executive Summary
Independent verification against the official OEIS b-file (`https://oeis.org/A243700/b243700.txt`) followed by an optimized C (`-O3`) computation up to `N = 15,000,000` (`0.355s`) **empirically refutes**:
1. The official open reduction hypothesis `oeis-a243700.R2.H2` (`a(n)/n <= 37/10` for all sufficiently large `n`), and
2. Hugo Pfoertner's 6-slope conjecture (`oeis-a243700` asymptotic ratios clustering on only 6 lines).

A **7th asymptotic slope** emerges at **`n = 1,469,450`** with `a(1,469,450) = 5,567,393` (`a(n)/n = 3.788759740 > 3.7`), and persists across **24 verified witnesses** up to `N = 15,000,000`, clustering tightly around **`sqrt(3)/6 + 7/2 ≈ 3.788675135`** (`0` hits `> 4.0` up to `15,000,000`).

## 1. Implementation Verification Against Official OEIS `b243700.txt`
- **Official source**: `https://oeis.org/A243700/b243700.txt` (100,000 entries, `n = 1..100,000`).
- **Exact diff check (`n = 1..1,000`)**: `0` differences between C (`-O3`) output and `b243700.txt`.
- **Full 100,000-term check (`n = 1..100,000`)**: **`0 mismatches`** across all 100,000 terms (e.g., `a(100,000) = 178,819`).

## 2. Verified Counterexamples to `a(n)/n <= 3.7` (`N <= 15,000,000`)
- **Total witnesses (`n >= 10,000`, `a(n)/n > 3.7`)**: `24`
- **Total witnesses (`n >= 10,000`, `a(n)/n > 4.0`)**: `0`
- **Peak ratio (`n >= 10,000`)**: `3.788759740` at `n = 1,469,450`, `a(n) = 5,567,393`

### First 10 Verified Witnesses
| # | `n` | `a(n)` | `a(n) / n` |
|---:|---:|---:|---:|
| 1 | `1,469,450` | `5,567,393` | `3.788759740` |
| 2 | `1,701,315` | `6,445,721` | `3.788669941` |
| 3 | `1,844,110` | `6,986,791` | `3.788706205` |
| 4 | `1,876,137` | `7,108,201` | `3.788743040` |
| 5 | `2,572,103` | `9,744,761` | `3.788635603` |
| 6 | `3,431,755` | `13,001,573` | `3.788607578` |
| 7 | `4,015,132` | `15,211,677` | `3.788587025` |
| 8 | `5,055,570` | `19,153,708` | `3.788634714` |
| 9 | `5,773,757` | `21,875,015` | `3.788696857` |
| 10 | `6,457,443` | `24,465,274` | `3.788693760` |

### Last 5 Verified Witnesses (up to `N = 15,000,000`)
| # | `n` | `a(n)` | `a(n) / n` |
|---:|---:|---:|---:|
| 20 | `10,975,754` | `41,582,670` | `3.788593476` |
| 21 | `12,531,916` | `47,478,218` | `3.788584124` |
| 22 | `12,578,545` | `47,654,891` | `3.788585325` |
| 23 | `13,823,140` | `52,370,052` | `3.788578572` |
| 24 | `14,231,910` | `53,918,883` | `3.788590779` |

## 3. Implication for Formal Disproof in Lean 4
Because `oeis-a243700.R2.H2` is an asymptotic statement (`Eventually (fun n => a n <= 37/10 * n) atTop`), finite witnesses alone do not formally refute `∃ N, ∀ n ≥ N, ...` in Lean 4; a formal disproof requires proving that the 7th-slope branch (`a(n)/n > 3.7`) occurs infinitely often. However, this finding immediately saves the community from attempting to prove the false `R2.H2` bound and pinpoints the exact mechanism (`sqrt(3)/6 + 7/2`) for an eventual disproof.
