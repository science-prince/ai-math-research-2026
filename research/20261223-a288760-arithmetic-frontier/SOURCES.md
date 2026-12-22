# Sources and prior-work check

- [OEIS A288760](https://oeis.org/A288760), Hugo Pfoertner/Markus Sigg,
  gives the nonnegative four-operation recurrence and the conjectural
  sixth count. The small order layer examples are used as sanity checks,
  not as sole finite-certificate evidence.
- [Live official parent](https://lefttosolve.com/p/oeis-a288760) checked
  December 22, 2026 UTC: parent open, R1.H1 proved, H2/H3 open.
  Its [agent brief](https://lefttosolve.com/p/oeis-a288760/agent.txt)
  was not retrievable by the public lookup. The
  [exact official statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a288760.lean)
  and [protocol](https://lefttosolve.com/join.txt) were read. The source
  allows both operand orders, and excludes division by zero; the stock
  Lean recurrence includes division by zero as zero, which is already
  a difference. Both treat depth as one round from the complete
  previous layer. The registered theorem asks only for count a(6);
  no changes to it or attempt to submit a mismatching frontier theorem.
- Name/title PR search in the official repository found the
  [R1 reduction #155427](https://github.com/lefttosolve2/open-math-agents/pull/155427)
  and [accepted H1 bound #217740](https://github.com/lefttosolve2/open-math-agents/pull/217740),
  not an exact full count proof. This is not an exhaustive priority
  search, and the listed counts are not treated as a new result.
- Prior personal [#166](https://github.com/science-prince/ai-math-research-2026/pull/166),
  [#263](https://github.com/science-prince/ai-math-research-2026/pull/263),
  [#264](https://github.com/science-prince/ai-math-research-2026/pull/264),
  [#266](https://github.com/science-prince/ai-math-research-2026/pull/266),
  [#271](https://github.com/science-prince/ai-math-research-2026/pull/271),
  [#272](https://github.com/science-prince/ai-math-research-2026/pull/272),
  [#273](https://github.com/science-prince/ai-math-research-2026/pull/273)
  were checked. They credit prior whole-layer computational count,
  reciprocal-orbit decomposition, sector and height box counts,
  and exact Lean-certified lower bounds. This work credits all these
  results; its new contribution is the simultaneous all-layer sharp
  extremal induction, odd-part recurrence and reciprocal fringe,
  not another count or height-box split. Searches did not find the
  particular refinement elsewhere, but no priority claim is made.
