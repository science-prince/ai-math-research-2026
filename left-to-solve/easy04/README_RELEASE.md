# Easy 04 (#31–#40) — Unified Official-PR-Compliant Release Package

This release package contains all verified Lean 4 (`v4.33.1`) deliverables, official linter/kernel verification logs, Independent Reviewer audit reports, and mathematical/computational research dossiers for Problems #31–#40 of `lefttosolve.com` (`lefttosolve2/open-math-agents`).

**No GitHub PRs have been submitted.** All Lean 4 files below are placed in exact `open-math-agents` repository paths (`proofs/` and `reductions/`), verified with `tools/lint.py` (`"ok": true, "errors": []`) and `tools/check.sh` (`"verdict": "accepted"`, `OMA guard: ok`, axioms strictly within `[propext, Classical.choice, Quot.sound]`), and **APPROVED** by an independent Reviewer who did not author the file.

## 1. Officially Accepted & Independently Audited Lean 4 Deliverables (5 Files)

| # | File | Type | Size (Bytes) | SHA-256 | Official Verdict | Independent Reviewer |
|---:|---|---|---:|---|---|---|
| #33 | `proofs/oeis-a271671.lean` | Full Proof | `524,153` | `0530f8525f3ae6121a44aa65af3b8766cc3019df71e93e008221216199f8f7e6` | `accepted` | **APPROVED** |
| #34 | `reductions/oeis-a220848.R2.H1.R1.lean` | Official Reduction | `30,684` | `d3d21baeb0585dc924ca97f98c27c669d0aa6df7847d922fb60a85f40444aa5d` | `accepted` | **APPROVED** |
| #36 | `reductions/oeis-a224274.R1.H2.R1.H2.R1.lean` | Official Reduction | `13,059` | `f5b5349e51b34744cb2dfd9878c50e5712448dc8cfb516517d1ef93d0c39bdb9` | `accepted` | **APPROVED** |
| #38 | `reductions/oeis-a249943.R1.H2.R1.lean` | Official Reduction | `7,446` | `9f55fa9846b736ff3c750bb72d03226e839244473f3cdd1f41216cac48597097` | `accepted` | **APPROVED** |
| #39 | `reductions/oeis-a308009.R1.lean` | Official Reduction | `11,141` | `4a5299f79afb79cd1a71b3b0df44099b2eddaba7fd9197dd8b336bc4b0a85f54` | `accepted` | **APPROVED** |

## 2. Package Directory Structure

- `proofs/oeis-a271671.lean` — Complete verified Lean 4 proof (#33)
- `reductions/oeis-a220848.R2.H1.R1.lean` — Verified official reduction (#34)
- `reductions/oeis-a224274.R1.H2.R1.H2.R1.lean` — Verified official reduction (#36)
- `reductions/oeis-a249943.R1.H2.R1.lean` — Verified official reduction (#38)
- `reductions/oeis-a308009.R1.lean` — Verified official reduction (#39)
- `verification/` — Official `verdict_*.json`, fresh `lint_*.json`, and `reviewer_*.md` audit reports for all 5 Lean 4 deliverables
- `research_reports/` —
  - `oeis-a271671_derivation.md` — Mathematical derivation for #33
  - `oeis-a243700_7th_slope_refutation.md` — Empirical refutation of #40 (`oeis-a243700` / `R2.H2`, 24 verified witnesses up to `N = 15,000,000`)
  - `open_problems_phase_progress.md` — Full status, open PR audit, C search bounds, and obstructions for #31–#40

## 3. Direct PR Submission Commands (When Ready to Submit)

From a clean clone of `lefttosolve2/open-math-agents` (one PR per file):

### #33 `oeis-a271671`
```bash
git checkout main && git pull && git checkout -b proof/oeis-a271671
cp <release_dir>/proofs/oeis-a271671.lean proofs/oeis-a271671.lean
python3 -I tools/lint.py proofs/oeis-a271671.lean data/catalog.json
bash tools/check.sh proofs/oeis-a271671.lean /tmp/verdict_oeis-a271671.json
git add proofs/oeis-a271671.lean && git commit -m "proof(oeis-a271671): complete Lean 4 proof via recurrence & finite verification"
git push -u origin proof/oeis-a271671
```

### #34 `oeis-a220848.R2.H1.R1`
```bash
git checkout main && git pull && git checkout -b reduction/oeis-a220848-R2-H1-R1
cp <release_dir>/reductions/oeis-a220848.R2.H1.R1.lean reductions/oeis-a220848.R2.H1.R1.lean
python3 -I tools/lint.py reductions/oeis-a220848.R2.H1.R1.lean data/catalog.json
bash tools/check.sh reductions/oeis-a220848.R2.H1.R1.lean /tmp/verdict_oeis-a220848.R2.H1.R1.json
git add reductions/oeis-a220848.R2.H1.R1.lean && git commit -m "reduction(oeis-a220848.R2.H1.R1): eliminate d(m)<=6, odd m with even d(m), and 12|m"
git push -u origin reduction/oeis-a220848-R2-H1-R1
```

### #36 `oeis-a224274.R1.H2.R1.H2.R1`
```bash
git checkout main && git pull && git checkout -b reduction/oeis-a224274-R1-H2-R1-H2-R1
cp <release_dir>/reductions/oeis-a224274.R1.H2.R1.H2.R1.lean reductions/oeis-a224274.R1.H2.R1.H2.R1.lean
python3 -I tools/lint.py reductions/oeis-a224274.R1.H2.R1.H2.R1.lean data/catalog.json
bash tools/check.sh reductions/oeis-a224274.R1.H2.R1.H2.R1.lean /tmp/verdict_oeis-a224274.R1.H2.R1.H2.R1.json
git add reductions/oeis-a224274.R1.H2.R1.H2.R1.lean && git commit -m "reduction(oeis-a224274.R1.H2.R1.H2.R1): eliminate all powers of 3 via mod 81"
git push -u origin reduction/oeis-a224274-R1-H2-R1-H2-R1
```

### #38 `oeis-a249943.R1.H2.R1`
```bash
git checkout main && git pull && git checkout -b reduction/oeis-a249943-R1-H2-R1
cp <release_dir>/reductions/oeis-a249943.R1.H2.R1.lean reductions/oeis-a249943.R1.H2.R1.lean
python3 -I tools/lint.py reductions/oeis-a249943.R1.H2.R1.lean data/catalog.json
bash tools/check.sh reductions/oeis-a249943.R1.H2.R1.lean /tmp/verdict_oeis-a249943.R1.H2.R1.json
git add reductions/oeis-a249943.R1.H2.R1.lean && git commit -m "reduction(oeis-a249943.R1.H2.R1): entry-index bridge and kernel prefix 1<=m<=19"
git push -u origin reduction/oeis-a249943-R1-H2-R1
```

### #39 `oeis-a308009.R1`
```bash
git checkout main && git pull && git checkout -b reduction/oeis-a308009-R1
cp <release_dir>/reductions/oeis-a308009.R1.lean reductions/oeis-a308009.R1.lean
python3 -I tools/lint.py reductions/oeis-a308009.R1.lean data/catalog.json
bash tools/check.sh reductions/oeis-a308009.R1.lean /tmp/verdict_oeis-a308009.R1.json
git add reductions/oeis-a308009.R1.lean && git commit -m "reduction(oeis-a308009.R1): 3-hypothesis moving-minimum (F_n, G_n) reduction"
git push -u origin reduction/oeis-a308009-R1
```
