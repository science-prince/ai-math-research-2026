LeftToSolve original_easy_03_20261222 — Blocked & Skipped Problems
* Date: 2026-12-22
Skipped (Already Solved on Upstream main)
Problem #3 — oeis-a246779.R1.H1
* Reason: Upstream proofs/oeis-a246779.R1.H1.lean already exists on lefttosolve2/open-math-agents (main, HTTP 200). Skipped per official rules.
Blocked (Genuinely Open Core — No Non-Trivial Reduction Without Restatement)
Problem #5 — oeis-a251411.R1.H2
* Target: ∀ k : ℕ, 86 < k → ¬ (1 ≤ k ∧ a k = k) where a is the Yellowstone permutation OEIS A098550 (a(n) is the least unused positive integer coprime to a(n-1) and sharing a factor with a(n-2)).
* Upstream Context: oeis-a251411.R1.lean already certified all k ≤ 86 and isolated H2 as the entry's open tail conjecture.
* Why Blocked: In Applegate et al. (2015, The Yellowstone Permutation, arXiv:1501.01669), A098550 is proved to be a permutation of ℕ, but finiteness of fixed points (a(k) = k) remains a genuinely open heuristic problem with no known algebraic or prime-factor obstruction separating k > 86 from k ≤ 86. Extending finite certification from k ≤ 86 to k ≤ 150 does not materially reduce the open tail, and splitting H2 into parity/primality cases without proving an unconditional obstruction would violate official anti-triviality guidelines.
Problem #6 — oeis-a257918.R1.H2
* Target: Set.SurjOn d {n | 1 ≤ n} {z : ℤ | 0 < z} where d is Clark Kimberling's Rule 1 difference sequence with a(1) = 2, d(1) = 2.
* Upstream Context: oeis-a257918.R1.lean already proved mapsTo_d (nonzero) and injOn_d (injectivity) and split surjectivity into H1 (negative) and H2 (positive), noting H2 is the open core of the A257918/A257882 conjecture.
* Empirical Investigation: Tested whether infinitely many "record Step-2" steps (a(k) = max A(k) when Step 2 fires) occur, which would force d(k+1) to equal the least unused positive integer. In the first 500 steps, Step 2 fires 250 times, but a(k) = max A(k) at Step 2 occurs only twice (k = 3 and k = 6), because every positive jump to a new record is immediately followed by a downward Step 1 jump. Thus the record-Step-2 reduction hypothesis is false, and any direct reformulation of nextH hitting every positive h reduces to a tautological restatement of H2.