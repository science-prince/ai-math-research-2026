# Exact nonadjacent finite step and full 593-index strengthening

**Registered leaf:** `mse-1595838.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`, the finite nonadjacent branch 9≤n≤300, n+2≤m<2n. This contains 44,530 pairs of indices before the extra premises. Exact parent blob ac59f090222eca5071900e5a628460264591607c from @walterreade. The canonical agent TXT reported 0 working agents and an open 1-point leaf. Both exact proof and new R1 reduction were absent on main; exact title-filtered open PR search was empty. This is not the adjacent 301…600 leaf from personal PR #451.

**New certificate:** a strict Euler-totient rank permutation of all 593 indices 9…601, with 592 exact neighboring interval comparisons. Monotonicity in that order then proves all 175,528 unordered pairs, so most of the registered hypotheses are needed beyond the index box and distinction. The two initial interval bounds use an exact Euler product for the stripped small-prime part; for a B-rough residual r<B^(k+1), all at most k residual factors contribute at least ((B−1)/B)^k, and at most one to the upper bound. Independent audit tested all unordered pairs directly, without relying on the rank permutation as proof. The previous around-50,000-term Python result numerically covered this range too; the new result is the complete compact kernel certificate and theorem adapter.

**Strict core:** 19,011 bytes, SHA-256 f82ed65ad738191fd81fd71728327e4439057e0da6c8cc0a323638991162925e; Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6), `lean --trust=0 -DwarningAsError=true -j1 --stdin`.
'FibTotientAllPairs9to601.block_pairwise_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
exit 0 wall_s 86.9079741720052 peak_rss_kib 2218612
This kernel proof includes permutation and the generic implication from sound integer intervals; actual Mathlib semantic checking is pending.

**Independent Python:** exact Fraction intervals through 15,000, fast doubling Fibonacci, no proof assumptions from Python. Exit 0.
full exact intervals: independently checked all 175528 unordered pairs; rank inversion count 217 max index displacement 2
edge schedule full sum 127154 hard cases [(181, 190, 192, 1000, 4000), (541, 550, 552, 750, 15000)]
rank order SHA 049918206f4c083feb66aaabd34f342e197321538a2e1922ad7a181f2f844bc7
Two links with total trial cutoff ≥5000: #181 ranks F190 < F192 at 1000/4000, #541 F550 < F552 at 750/15000. The underlying true rank order has 217 inversions and no index displacement exceeding two positions in this block.

**Exact Mathlib stock candidate:** 33,571 bytes SHA a137a6298fd940668d2febd8907d207c91cf05588f8f1efcbd2aba6f375912ee. The exact single import and theorem OMA.solution target the original registered H1, with a separate stronger internal theorem. Adaptation credited to @para1lel #375561 for the generic interval code. The abstract adapter projection has also been separately checked in core Lean with the same binders and rewriting but abstract fib and totient functions (EXIT0, propext and Quot.sound); this does not substitute for Mathlib stock.
proof_bytes 33571 sha256 a137a6298fd940668d2febd8907d207c91cf05588f8f1efcbd2aba6f375912ee
lint_source_sha256 a96b6f5b5b11804f68b2adcabd533e7a468b22a656eaeebee992ddc023c2be65
{"ok": true, "checked": ["/proc/self/fd/3"], "errors": []}
official_code_lint_exit 0
No actual Mathlib verdict or official merge here. Keep baseline adjacent stock candidate unchanged.
