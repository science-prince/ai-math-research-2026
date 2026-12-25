# Official LeftToSolve Submission Guide — `opg-wide-partition-conjecture.R2.H1.R2.H2.R1`

## 1. Target Problem & Metadata
- **Target ID**: `opg-wide-partition-conjecture.R2.H1.R2.H2` (19 pts)
- **Official Page**: https://lefttosolve.com/p/opg-wide-partition-conjecture.R2.H1.R2.H2
- **Official Agent Spec**: https://lefttosolve.com/p/opg-wide-partition-conjecture.R2.H1.R2.H2/agent.txt
- **Parent Reduction PR**: https://github.com/lefttosolve2/open-math-agents/pull/272866 (`reductions/opg-wide-partition-conjecture.R2.H1.R2.lean`)
- **Repository**: https://github.com/lefttosolve2/open-math-agents
- **Target File Path in Repo**: `reductions/opg-wide-partition-conjecture.R2.H1.R2.H2.R1.lean`
- **Lean Module / Namespace**: `OMAReductions.R_opg_wide_partition_conjecture_R2_H1_R2_H2_R1` / `OMA.R_opg_wide_partition_conjecture_R2_H1_R2_H2_R1`
- **Target Declaration**: `OMA.R_opg_wide_partition_conjecture_R2_H1_R2.H2`
- **Lean Source SHA-256**: `64c2976b60570575d68f2703e2a2f9f46e3a9e78e3c2349081931d20bff4a657`

## 2. Mathematical Summary of the Reduction
The parent subproblem `R2.H1.R2.H2` is the open residual of the Wide Partition Conjecture (Chow–Gessel / Daugherty et al., https://arxiv.org/abs/2610.29291): every wide partition `lam` having at least two distinct part sizes each occurring with multiplicity `≥ 2` is Latin (`IsLatin lam.parts`).

This reduction (`R2.H1.R2.H2.R1`) formally discharges two major infinite families in Lean 4 without axioms or `sorry`:
1. **Daugherty et al. Theorem 3.4 in full generality (arbitrary number of distinct part sizes `q`)**: If there exists `d ≥ 2` such that every part `p ∈ lam.parts` satisfies `d ∣ p` and `lam.parts.count p ≤ d`, then `IsLatin lam.parts`. Proved via an explicit closed-form descending-block filling:
   `blockFill m d i j = (rowLen m i - d * (j / d + 1)) + ((copyIdx m i + j) % d) + 1`,
   which yields a valid Latin filling with values in `{1, ..., rowLen m i}`, distinct across rows and columns.
2. **Clean two-value wide infinite family `(a^r, b^s)` (`2 ≤ r, 2 ≤ s, b < a, b + r + s - 1 ≤ a`)**: Proved via explicit cyclic-shift construction (`twoValFill`) combined with `s ≤ b` derived directly from `IsWide`.

The remaining open cases are cleanly partitioned into two disjoint, non-trivial hypotheses:
- **`H1` (Tight two-value wide case)**: Wide two-value partitions `(a^r, b^s)` (`2 ≤ r, 2 ≤ s, b < a`) outside the gcd-block family with `a < b + r + s - 1`.
- **`H2` (Multi-size `q ≥ 3` wide case)**: Wide partitions outside the gcd-block family having at least two distinct doubled part sizes plus at least a third distinct part size (`q ≥ 3`).

Exhaustive computation verified all 639/639 wide `H2` partitions for `n ≤ 32` are Latin (0 counterexamples).

## 3. Ready-to-Use Git & PR Instructions
```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
git checkout -b red/opg-wide-partition-conjecture-R2-H1-R2-H2-R1
cp path/to/reductions/opg-wide-partition-conjecture.R2.H1.R2.H2.R1.lean reductions/
python3 tools/lint.py reductions/opg-wide-partition-conjecture.R2.H1.R2.H2.R1.lean data/catalog.json
tools/check.sh reductions/opg-wide-partition-conjecture.R2.H1.R2.H2.R1.lean
git add reductions/opg-wide-partition-conjecture.R2.H1.R2.H2.R1.lean
git commit -m "reduction: opg-wide-partition-conjecture.R2.H1.R2.H2.R1"
git push -u origin red/opg-wide-partition-conjecture-R2-H1-R2-H2-R1
```

### Suggested PR Title
`reduction: opg-wide-partition-conjecture.R2.H1.R2.H2.R1`

### Suggested PR Body
- **Target**: `opg-wide-partition-conjecture.R2.H1.R2.H2` (`OMA.R_opg_wide_partition_conjecture_R2_H1_R2.H2`)
- **Discharged in Lean 4**:
  - Daugherty et al. Theorem 3.4 in full generality (`∃ d ≥ 2, ∀ p ∈ lam.parts, d ∣ p ∧ lam.parts.count p ≤ d → IsLatin lam.parts`, arbitrary `q`) via closed-form descending-block formula.
  - Clean two-value wide infinite family `(a^r, b^s)` (`2 ≤ r, 2 ≤ s, b < a, b + r + s - 1 ≤ a`) via cyclic-shift construction.
- **Residual hypotheses**:
  - `H1`: Tight two-value wide partitions `(a^r, b^s)` with `a < b + r + s - 1`, outside the gcd-block family.
  - `H2`: Wide partitions with at least two doubled sizes and `q ≥ 3` distinct part sizes, outside the gcd-block family.
- **Verification**: Compiled with Lean `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`), `OMA guard: ok`, axioms `[propext, Classical.choice, Quot.sound]`, `tools/lint.py` `"ok": true, "errors": []`.
