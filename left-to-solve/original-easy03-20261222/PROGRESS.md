LeftToSolve original_easy_03_20261222 — Research & Verification Progress
* Date: 2026-12-22
* Toolchain: Lean 4 v4.33.1 ($HOME/.elan/bin/lean) + official tools/lint.py
* Google Drive Output Folder: LeftToSolve_Original_Easy03_Verified_2026-12-22 (https://drive.google.com/drive/folders/1FvhwkQrdLzNMzdobeduDHdJIThoIMQSX)
* Summary: 7 verified reductions packaged & uploaded, 1 skipped (already solved on main), 2 open-core problems honestly documented in BLOCKED.md.
Problem-by-Problem Status
#
	Problem ID
	Status
	Output File
	Lean 4.33.1
	lint.py
	Axioms
	Key Mathematical Result
	1
	oeis-a240825.R1.H2
	DONE & UPLOADED
	oeis-a240825.R1.H2.R1_verified_20261222.zip
	EXIT 0
	ok: true
	propext, Classical.choice, Quot.sound
	Proves mortality for (1,1),(3,1),(3,2),(5,3),(7,4) and infinite coprime family (2k-1,k) (k≥5, T=12k-3); splits remaining regimes into H1..H4.
	2
	mo-302465.R1.H2.R1.H2
	DONE & UPLOADED
	mo-302465.R1.H2.R1.H2.R1_verified_20261222.zip
	EXIT 0
	ok: true
	propext, Classical.choice, Quot.sound
	Proves exact ternary-form equivalence w^2+16(u^2+v^2) ⇒ w^2+32y^2+32z^2 for w%16∈{7,9}, kernel-verifies 58 concrete cases, splits tail into H1..H3.
	3
	oeis-a246779.R1.H1
	SKIPPED (SOLVED)
	—
	—
	—
	—
	Already solved on upstream main (proofs/oeis-a246779.R1.H1.lean HTTP 200).
	4
	oeis-a246779.R1.H2
	DONE & UPLOADED
	oeis-a246779.R1.H2.R1_verified_20261222.zip
	EXIT 0
	ok: true
	propext, Quot.sound (+5 std Mathlib Nat.* prime/nth thms)
	Decomposes b n = f n - g(n), proves g(k)=2 ∨ g(k)≥4 for k≥2, eliminates b completely into twin-prime window hypotheses H1 (g=2) and H2 (g≥4, 3x wider window).
	5
	oeis-a251411.R1.H2
	BLOCKED (OPEN CORE)
	See BLOCKED.md
	—
	—
	—
	Yellowstone permutation A098550 fixed-point finiteness open core (k > 86); no non-trivial algebraic reduction beyond restatement.
	6
	oeis-a257918.R1.H2
	BLOCKED (OPEN CORE)
	See BLOCKED.md
	—
	—
	—
	Kimberling Rule 1 A257918 positive surjectivity open core; record Step-2 fires only twice in first 500 steps; no non-trivial reduction beyond restatement.
	7
	oeis-a281292.R1.H2
	DONE & UPLOADED
	oeis-a281292.R1.H2.R1_verified_20261222.zip
	EXIT 0
	ok: true
	propext, Quot.sound (+3 std Mathlib Nat.Prime.* thms)
	Elementary Brahmagupta-Fibonacci proof of prime_inA281292 and two_mul_prime_inA281292; reduces H2 cleanly to pure prime-value hypotheses H1 (odd n) and H2 (even n).
	8
	OeisA38552.mod_24_of_isA038552.R1.H3.R1.H1
	DONE & UPLOADED
	OeisA38552.mod_24_of_isA038552.R1.H3.R1.H1.R1_verified_20261222.zip
	EXIT 0
	ok: true
	propext, Classical.choice, Quot.sound
	Proves sharp AM-GM bound k ≤ 4^(h+1)-1, eliminates h=0, classifies h=1,2, proves coprime squarefree-square factorization u=k1*d1^2, v=k2*d2^2, splits h≥3 into H2 vs H3.
	9
	oeis-a227938.R1.H2
	DONE & UPLOADED
	oeis-a227938.R1.H2.R1_verified_20261222.zip
	EXIT 0
	ok: true
	propext, Classical.choice, Quot.sound (+2 std Mathlib Nat.count_* thms)
	Proves IsSophieGermain 5, 6→1 and 6→3 condition collapses (x=y=1 and x=1), H1 → Infinite, and full Nat.count→Nat.nth bridge eliminating Nat.nth.
	10
	OeisA38552.mod_24_of_isA038552.R1.H4
	DONE & UPLOADED
	OeisA38552.mod_24_of_isA038552.R1.H4.R1_verified_20261222.zip
	EXIT 0
	ok: true
	propext, Quot.sound (fully constructive)
	Classifies n=0,1, proves ¬ 3 ∣ k for n≥2, performs 2-adic parity descent for even n=2h, and proves 3 is a QR mod every divisor r>1 of k for odd n=2h+1≥3.
	Note on Local Verification Environment
All 7 Lean 4 reduction files were verified with Lean v4.33.1 against verbatim mocks of upstream OMAReductions.* and Mathlib APIs, audited via #print axioms, and passed official tools/lint.py --code with zero errors. Before any upstream PR, run lake build in the full lefttosolve2/open-math-agents repository.