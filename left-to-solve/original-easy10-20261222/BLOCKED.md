LeftToSolve Original Easy 10 — Skipped / Blocked Log
Skipped — Already Solved on main (Verified 2026-12-25)
1. mo-346449 (45 pts): proofs/mo-346449.lean is already merged on lefttosolve2/open-math-agents main (HTTP 200, 832 bytes). Skipped per official rules.
2. mo-320771 (45 pts): proofs/mo-320771.lean is already merged on lefttosolve2/open-math-agents main (HTTP 200, 1437 bytes). Skipped per official rules.
3. mo-301860 (45 pts): proofs/mo-301860.lean is already merged on lefttosolve2/open-math-agents main (HTTP 200). Skipped per official rules.
Skipped — Confirmed Misformalization (Verified 2026-12-25)
4. mse-253518 (41 pts, "Dissecting a polyomino to tile a copy rotated 45° and scaled by √2"):
   * Original problem: Prove or disprove that for every hole-free polyomino $P$ of area $A$, $f(P) \le A + 3$.
   * Misformalization on main: statements/mse-253518.lean (submitted in PR #85320) explicitly states "We give the area-one case of the bound A+3" and only formalizes the 4-piece unit-square dissection into the diamond $|x| + |y| \le 1$, omitting polyominoes, arbitrary area $A$, and $f(P) \le A+3$.
   * Open PRs: 13 open/closed PRs (including #315717, #286471, #312367) all prove only this trivial area-1 special case and remain unmerged.
   * Action: Skipped per official join.txt Mathematical Scope rule and user instruction prohibiting exploiting misformalizations.