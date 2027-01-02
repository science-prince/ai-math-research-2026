# Actual unmodified stock checker: two-step reduction accepted

Status: **the reduction was accepted locally by the original public Open Math Agents checker.** No official pull request was opened, no official target was marked solved, and the two child hypotheses were not individually submitted or tested as official stock steps. The separate complete local Lean proof of the exact leaf is at `f9fad3eef3a51706474f04a85a2d43ecc613a7f4`; its exact cubic-equation terminal receipt/source-only graph is at `2547f7d9e58abe5dde39dcea728b3ad95de33dc0`.

The intended reduction of `mse-3202090.R1.H2.R3.H1` has two substantive mathematical obligations:
1. For a hypothetical even-exponent cubic solution with the given prime and size conditions, the smaller prime satisfies `q < 590^3 = 205379000`.
2. Within the resulting prime grid `q = 25+24j`, `j < 8557458`, no cubic solution exists in either admissible exponent class modulo 6.

The reduction includes the ordinary case split and uses the credited upstream R2/R3 odd and grid arguments and the already merged parent local equation test (upstream commits `90911ccf1ea6ca3b6e274ce5bb3db5267db3344e`, `f95665cffb41a1df7339fb7e8b39c790b3473124`; attribution retained in source).

## Distinct actual runs

- The *earlier stopped dependency run* is recorded separately at `cee88e4646fc4cc1a27d3b77fc0a3aa378648490`. It produced no original verdict and is not a rejection.
- The official pinned public Mathlib cache was successfully populated using `lake exe cache get Mathlib`: 8,690 cache units extracted, `Mathlib.olean` present. The raw log uses terminal CR/escape characters. No remote CI/Colab compute was used.
- **V1**, 503.63 s total: original stock EXIT1, `rejected / does not compile`, including a downstream `sorryAx`. Raw JSON/stdout/timing are distinct.
- **V2**, 108.77 s total: original stock EXIT1 with the same syntax issue. Spacing `q < p` alone did not fix it; the error position moved consistently with the whitespace. Pinned Mathlib `Mathlib/Combinatorics/Matroid/Minor/Order.lean:51` defines a longer token `≤m`, so the affected compact form `14≤m` did not have its intended lexical meaning.
- **V3**, 102.71 s total (74.41 s Lean): only relational whitespace changed from V1/V2. Original stock **EXIT0**, **accepted**, **OMA guard: ok**, exact intended theorem, and only `propext, Classical.choice, Quot.sound`. Lean reported harmless unreachable/unused tactic warnings. [Raw verdict](diagnostics/check-v3.original.json) is authoritative. [Accepted source](source/stock-reduction.v3.lean) SHA-256 is `eb9b75c9e8d2fd774a1a356fc74202ea75800a33d416c0d6322e63a7e943ef1e`.

## Original checker and environment
- Open Math Agents public base: `e7e408922d9e8bba260a8a9dbd436a6ade78fe9f`; original `tools/check.sh` blob `d399e72ec239fd59ca92b7bc720d42580d471c12`; original lint blob `0b4b429aaa70dccf629d6c7b668659c8b2b2b995`.
- Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; Lean 4.33.1 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- The argument to the unchanged checker was `reductions/mse-3202090.R1.H2.R3.H1.R1.lean` under the original public target layout, using that source only, an exact pinned local FC checkout and the recorded public ancestor definitions. Neither the original checker nor its guard or source limits were modified.
