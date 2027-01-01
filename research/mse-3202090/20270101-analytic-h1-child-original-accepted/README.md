# Exact analytic child H1: original local checker accepted

**Personal research archive, not an official child PR or official merge.** Official reduction [#429511](https://github.com/lefttosolve2/open-math-agents/pull/429511) was already merged at `aeb7bedf1e43d8334f89133b370a2d111e4da8e6`. This checkpoint proves its analytic child `mse-3202090.R1.H2.R3.H1.R1.H1` exactly. It does not submit or officially close the finite child H2, the parent leaf, or the entire original MSE question.

## Proof and original verification
* The exact file `mse-3202090.R1.H2.R3.H1.R1.H1.lean` has 16,511 lines and 738,900 bytes (default cap 1,850 KiB). First import is the merged parent module; all other imports are standard targeted Mathlib. The theorem type is the parent's actual `H1` constant and bounds an assumed cubic solution with smaller odd prime q by `q < 590^3 = 205379000` for even m ≥ 14.
* Git blob `f884e428a7c9c2651681faf49a40f9b82b37841d`; SHA-256 `5aca9cefb60ee8b74916e7a22e98871a91f1489af6aac8e59e3f06a332de3c26`.
* Upstream OMA `071350008730fa3492306ed73a618f48680c6805`; checker blob `d399e72ec239fd59ca92b7bc720d42580d471c12`; lint `0b4b429aaa70dccf629d6c7b668659c8b2b2b995`; guard `b706f59bb5a3532a0bbff16dc0ca4003d4095aa2`; parent reduction `f34f8498bc1befe8d7e915c328fdbd1ad519579b`. All 367 sparse files required for this run were hash-matched to actual public main before the unchanged checker was invoked.
* Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; Lean 4.33.1 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
* Real original `tools/check.sh` **EXIT0 / verdict accepted / OMA guard: ok**. Only `propext, Classical.choice, Quot.sound`. Local wall 767.14s, of which 271.89s building imported modules and 485.54s Lean. This was not an official GitHub CI run or a CircleCI/Colab run.
* Earlier broad-Mathlib experiments were standalone diagnostics, not original checker results: V8 failed on the `→Co` token prefix of an unspaced `→Complex` occurrence; V9 used safe spacing but reached its independent 480s cap. The accepted V10 uses the narrower verified imports. The earlier independently typed V7 (also not original stock) remains at `57b86f95ed8558e154384fe5b5349a53e5376381`.

## Raw output
`analytic-child.stock.v10.original.json` is the exact original verdict JSON, including the guard and axiom audit. `analytic-child.stock.v10.original.actual.log` gives the original timed phases. No checker source was modified.

* `analytic-child.stock.v10.original.json` SHA-256 `b2883a8118579afcd622f0675ea3bf076116e1de9a9096c5638730f3afbd6550`
* `analytic-child.stock.v10.original.actual.log` SHA-256 `8a59d46a9202b0ac185f238a574fcd849071873f5105f81871b197f450feb176`
* `analytic-child.stock.v10.original.timing.log` SHA-256 `e3d2c748ad27e438688155e956faf7369e8cbe0069ac56731b665ccc77c80e94`
* `analytic-child.stock.v10.source.sha256` SHA-256 `2e1a7d56f3f21084232f551bebcea1346bcc8741eba2663bd51512b03ace4588`
* `analytic-child.stock.v10.source.timing-info` SHA-256 `b65a81beec4fb9d1da346ff58e1123c0c6610d82e0e6a57579226ab3c58203c4`
* `analytic-child.stock.v10.main.lint.log` SHA-256 `6f80fac21c797a1582ee161e453885f912cfd26b290863d33964204282bee6d3`
* `analytic-child.stock-matched-source-manifest.tsv` SHA-256 `828d6acbe6a191325ac084601a4fdd2e78e040bbb7e7f37542968172e221d1a6`
* `analytic-bound.local.v8.timing.log` SHA-256 `088fed97bece043efc02688619e403d6634b1675d0836cb207da1ddeef582edf`
* `analytic-bound.local.v9.timing.log` SHA-256 `a1e3a8a5dbc64fdce2e2ad7152d23a4d563f35411a34b8ef10a8856fd8242039`
