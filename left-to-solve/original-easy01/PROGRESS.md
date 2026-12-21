LeftToSolve Original Easy 01 — Verification & Delivery Progress
Batch: lefttosolve_original_easy_01_20261220.html (10 problems) Target Repository: lefttosolve2/open-math-agents (Lean v4.33.1, Mathlib) Drive Output Folder: LeftToSolve_Original_Easy01_Verified_2026-12-21 (https://drive.google.com/drive/folders/1TjmGiHHSvOqtzNULUcr37AVX_dESi-8_) Updated: 2026-12-20
Summary Table
#
Problem ID
Type / Strategy
Files
tools/lint.py
Lean v4.33.1 Kernel
PR Conflict / Audit Flag
Status
1
mse-4848183
Direct Proof
proofs/mse-4848183.lean
ok: true
PASS (0 err, 0 warn)
Active Statement Audit Flag (2026-11-30); 5 open PRs
Kernel-verified (pending #print axioms + .zip after VM restart)
2
mo-103196
Direct Proof
proofs/mo-103196.lean
ok: true
PASS (0 err; 2 minor warns cleaned)
5 open PRs; formalizes author's side-remark example
Kernel-verified (warning-cleaned .lean uploaded; pending #print axioms + .zip)
3
mse-3336724
Reduction (R1)
reductions/mse-3336724.R1.lean
ok: true
PASS (0 err, 0 warn)
0 open PRs, faithful, genuinely open
Kernel-verified (pending #print axioms + .zip after VM restart)
4
oeis-a103469.R1.H2
Reduction (R2) + Step (R2.H1)
reductions/oeis-a103469.R1.H2.R2.lean, proofs/oeis-a103469.R1.H2.R2.H1.lean
Both ok: true
PASS (both 0 err, 0 warn)
R2 avoids open PR #296934 on R1
Kernel-verified (pending #print axioms + .zip after VM restart)
5
oeis-a007497.R2.H2
Reduction (R1) + Step (R1.H1)
reductions/oeis-a007497.R2.H2.R1.lean, proofs/oeis-a007497.R2.H2.R1.H1.lean
Both ok: true
PASS (both 0 err, 0 warn)
0 open PRs, open conjecture (∀ n > 34, 9 ∣ a(n))
Kernel-verified (pending #print axioms + .zip after VM restart)
6
oeis-a108069.R3.H1
Reduction (R2) + Step (R2.H1)
reductions/oeis-a108069.R3.H1.R2.lean, proofs/oeis-a108069.R3.H1.R2.H1.lean
Both ok: true
PASS (both 0 err, 0 warn)
R2 avoids open PR #282110 on R1
Kernel-verified (pending #print axioms + .zip after VM restart)
7
oeis-a029766
BLOCKED (Misformalization)
— (Do NOT submit disproof PR)
N/A
N/A
Active Audit Flag (#157239, #174734); 2 unmerged disproof PRs
BLOCKED — see BLOCKED.md
8
oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H3
Direct Step Proof
proofs/oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H3.lean
ok: true
Pending (VM stopped during build)
Open PR #311088 (@vavo)
Written, lint.py passed; .lean uploaded; pending Lean kernel compile + #print axioms
9
oeis-a108068.R1.H2.R2.H1
Reduction (R2) + Step (R2.H1)
reductions/oeis-a108068.R1.H2.R2.H1.R2.lean, proofs/oeis-a108068.R1.H2.R2.H1.R2.H1.lean
Both ok: true
Pending (VM stopped during build)
R2 avoids open batch PR #276975 on R1
Written, lint.py passed; .lean uploaded; pending Lean kernel compile + #print axioms
10
oeis-a108068.R1.H2.R2.H2
Reduction (R2) + Step (R2.H1)
reductions/oeis-a108068.R1.H2.R2.H2.R2.lean, proofs/oeis-a108068.R1.H2.R2.H2.R2.H1.lean
Both ok: true
Pending (VM stopped during build)
R2 avoids open batch PR #276975 on R1
Written, lint.py passed; .lean uploaded; pending Lean kernel compile + #print axioms
Highest-Value Clean PR Candidates (Zero Competing PRs / Uncontested Slots)
#3 mse-3336724 (reductions/mse-3336724.R1.lean) — 0 open PRs, faithful, Lean v4.33.1 kernel-verified.
#5 oeis-a007497.R2.H2 (R1 + R1.H1) — 0 open PRs, genuine multiplicativity reduction + proved H1, Lean v4.33.1 kernel-verified.
#4 oeis-a103469.R1.H2 (R2 + R2.H1) — uncontested R2 slot (competing PR #296934 is a trivial n = 4 split on R1), escape-vertex injection + exact cardinality formula, Lean v4.33.1 kernel-verified.
#6 oeis-a108069.R3.H1 (R2 + R2.H1) — uncontested R2 slot (competing PR #282110 is a trivial n = 21! split on R1), symmetry + 3-nested-pair reduction, Lean v4.33.1 kernel-verified.
#9 oeis-a108068.R1.H2.R2.H1 (R2 + R2.H1) & #10 oeis-a108068.R1.H2.R2.H2 (R2 + R2.H1) — uncontested R2 slots avoiding batch PR #276975, converse of binomial_step proved in H1 + pure Diophantine core in H2 (pending Lean kernel compile after VM restart).
Next Step After Sandbox VM Restart
All 14 Lean files are saved in persistent storage at /working_dir/c_f3fe35b935fe4e88/workspace/oma_repo/. On the next turn (fresh VM), run Lean v4.33.1 kernel compile for #8, #9, #10, run #print axioms on all 9 targets (#1–#6, #8–#10), bundle each into its .zip package with README_SUBMISSION.md, MATH_DERIVATION.md, and VERIFICATION_LOG.txt, and upload all 9 .zip archives to this Drive folder.
