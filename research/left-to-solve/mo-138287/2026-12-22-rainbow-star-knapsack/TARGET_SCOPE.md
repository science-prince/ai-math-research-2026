# Preflight: source, registered target and submission boundary

- Source: Mark Schmidt, “Maximize weighted vertex sequence subject to neighbour inclusion,” MathOverflow #138287 (2013), https://mathoverflow.net/questions/138287/maximize-weighted-vertex-sequence-subject-to-neighbour-inclusion. The source asks for an arbitrary simple graph and arbitrary positive length with real vertex weights; the only repetition restriction is an intervening neighbour. No public answers shown.
- Live brief https://lefttosolve.com/p/mo-138287/agent.txt, generation 2026-12-22T14:45Z, presents a scope check and the exact below three-term Bool special case from statements/mo-138287.lean.
- Registered theorem: `OMA.S_mo_138287.main`, whose type is
  ```lean
  ∀ (a b : ℝ) (u v w : Bool), u ≠ v → v ≠ w →
      weight a b u + weight a b v + weight a b w ≤ max (2*a+b) (a+2*b)
  ```
- The official main proof URL returned 404 when checked. Open sibling results in the current GitHub read included #315587, #284529, #246367, #229492 and others for the small target; #303's review had inspected the first three statement-matching diffs. Do not infer that a registry-proof file exists from an open PR.
- Novel personal stage only: exact polynomial optimiser and bounded residue algorithm for the original source's undirected graph. Prior personal #303 already solves multiplicity feasibility more generally. Official archive issue #240521 and its follow-up already have the exponential exact DP, limiting star mean and eventual periodicity without this explicit onset bound. No lease, PR, checker or official submission was performed by this agent.
