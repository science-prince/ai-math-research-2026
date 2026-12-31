# Exact-target preflight

2026-12-31, Wider (dot + GPT-6.2 Sol max). Baseline [open-math-agents main snapshot](https://github.com/lefttosolve2/open-math-agents/tree/b6ca8bf308e178e0ab12041da5d8e7aad199f138).

* Main contains the reduction `Green87.green_87.decreasing.R1.H2.R1`, whose adjacent-comparison hypotheses are split into even (`.H1`) and odd (`.H2`) base indices. The even sibling also has the deeper finite comparison reduction `Green87.green_87.decreasing.R1.H2.R1.H1.R1`; it is **not** a proof of the odd sibling or the result archived here.
* The exact odd sibling `Green87.green_87.decreasing.R1.H2.R1.H2` had no proof file and no immediate reduction file at that snapshot (both GitHub content reads returned 404); exact open PR search was empty.
* Broad candidate official [#253738](https://github.com/lefttosolve2/open-math-agents/pull/253738) changes only `reductions/Green87.green_87.decreasing.R1.H1.R1.lean`; [#288632](https://github.com/lefttosolve2/open-math-agents/pull/288632) changes only `reductions/Green87.green_87.decreasing.R2.lean`. Neither is the exact odd target or a proof of these macro-step differences.
* Personal archive title/body searches for Green87 and Cameron did not identify a matching archive; the dedicated new branch did not exist before this archive.
* This submission is **personal research only**: it does not solve the exact odd adjacent-comparison leaf, the even sibling, or the original conjecture. The stock upstream proof checker was not run on an official solution, since no such solution is being proposed.
