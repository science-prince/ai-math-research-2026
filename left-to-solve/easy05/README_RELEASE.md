# LeftToSolve — Easy 05 (#41–#50) Unified PR Release Package

This unified release package consolidates **all verified, Independent-Reviewer-approved Lean `v4.33.1` deliverables** for the **10 Easy 05 problems (#41–#50)** targeting [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents).

- **Total Problems Covered**: **10 / 10** (#41–#50)
- **PR-Ready Reductions (`reductions/`)**: **9** verified Lean files (all `tools/lint.py` `ok: true, errors: []`)
- **Zero-Sorry Full Step Proofs (`proofs/`)**: **4** verified Lean files (all `tools/lint.py` `ok: true, errors: []`)
- **Zero-Sorry Step Disproof + False-Step Review Report (`false_step_reports/`)**: **1** (`#49 OeisA93818.conjecture`, `¬ OMA.R_OeisA93818_conjecture_R1.H2`)
- **Verification Standard**: Lean `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`), zero `sorry`, zero `native_decide`, zero custom axioms (`#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`), 100% Independent Reviewer subagent audited and approved.

---

## Complete Inventory (#41–#50)

| # | Problem ID | Type | Deliverable Path(s) | Status |
|---|---|---|---|---|
| **41** | `oeis-a394752` | Reduction | `reductions/oeis-a394752.R1.H2.R1.lean` | Lint OK · Lean 4.33.1 OK · Reviewer APPROVED |
| **42** | `oeis-a345257` | Reduction | `reductions/oeis-a345257.R1.H3.R1.lean` | Lint OK · Lean 4.33.1 OK · Reviewer APPROVED |
| **43** | `oeis-a363381` | Reduction | `reductions/oeis-a363381.R2.H2.R1.lean` | Lint OK · Lean 4.33.1 OK · Reviewer APPROVED |
| **44** | `oeis-a249565` | Reduction + **Full Proof** | `reductions/oeis-a249565.R1.lean`<br>`proofs/oeis-a249565.R1.H1.lean` | Lint OK · Lean 4.33.1 OK · Reviewer APPROVED |
| **45** | `oeis-a006018` | Reduction | `reductions/oeis-a006018.R1.H1.R1.lean` | Lint OK · Lean 4.33.1 OK · Reviewer APPROVED |
| **46** | `oeis-a082991` | Reduction + **Full Proof** | `reductions/oeis-a082991.R1.H2.R1.lean`<br>`proofs/oeis-a082991.R1.H2.R1.H1.lean` | Lint OK · Lean 4.33.1 OK · Reviewer APPROVED |
| **47** | `oeis-a205510` | Reduction + **Full Proof** | `reductions/oeis-a205510.R3.lean`<br>`proofs/oeis-a205510.R3.H2.lean` | Lint OK · Lean 4.33.1 OK · Reviewer APPROVED |
| **48** | `oeis-a400000` | Reduction | `reductions/oeis-a400000.R1.H2.R1.lean` | Lint OK · Lean 4.33.1 OK · Reviewer APPROVED |
| **49** | `OeisA93818.conjecture` | **Step Disproof** + Review Report | `false_step_reports/OeisA93818.conjecture.R1.H2.disproof.lean`<br>`false_step_reports/FALSE_STEP_REVIEW_REPORT_OeisA93818_R1_H2.md` | Lean 4.33.1 OK · Reviewer APPROVED (hold PR until `tools/step-disproofs-enabled` is live) |
| **50** | `oeis-a401145` | Reduction + **Full Proof** | `reductions/oeis-a401145.R1.H2.R1.lean`<br>`proofs/oeis-a401145.R1.H2.R1.H1.lean` | Lint OK · Lean 4.33.1 OK · Reviewer APPROVED |

---

## PR Submission Instructions

1. **Standard Reductions & Proofs (`reductions/`, `proofs/`)**:
   - Copy each file directly into the matching directory in a clean branch of `lefttosolve2/open-math-agents`.
   - For paired deliverables (`#44`, `#46`, `#47`, `#50`), submit the reduction PR first (or check whether the repo permits pairing a reduction with its child proof in a single PR / stacked PRs once the reduction is merged).
   - Verify locally before pushing:
     ```bash
     python3 -I tools/lint.py <path/to/file.lean> data/catalog.json
     ```
2. **False-Step Disproof (`#49 false_step_reports/`)**:
   - On `main`, `tools/step-disproofs-enabled` is currently absent. Submit `FALSE_STEP_REVIEW_REPORT_OeisA93818_R1_H2.md` (with the attached Lean disproof `OeisA93818.conjecture.R1.H2.disproof.lean`) as a GitHub Issue / False-Step Review Report, or submit as a formal disproof PR once step disproofs are enabled.

---

## Supporting Documents in This Package

- `AUDIT_REPORTS.md` — Detailed Lean kernel, official linter, axiom, and Independent Reviewer subagent audit records for all 10 problems.
- `RESEARCH_DOSSIER.md` — Deep mathematical & computational research dossier documenting C++ verifications, literature findings, and exact obstructions for the remaining open analytic/combinatorial cores.
