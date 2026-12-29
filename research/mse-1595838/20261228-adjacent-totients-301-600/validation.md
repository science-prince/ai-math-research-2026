Exact H1 candidate mse-1595838.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1; frozen 2026-12-28T13:39:19Z.
Official agent brief (curl read-only): https://lefttosolve.com/p/mse-1595838.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1/agent.txt, generated 2026-12-28T13:27Z; 0 active agents, 1 point; exact theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1.
Official parent blob 5b5ed9c1318a382b71c952a8d81675219a708fb2 fetched by science-prince connector. Exact proof and R1 reduction absent (404); exact open PR search empty. Adjacent lower interval [9,300] proof by @para1lel #375561, blob 2ace2169cbdf16598630db8a28cd30db69a1007a, is the upstream Apache-2.0 generic bound code (credited in the candidate).

Strict standalone core: 5877 bytes, SHA-256 ab3075a5c8eb04e3b058ee0ad5cce43b9c0e2fa9a00c77cd6280c6012156005a. Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6), command lean --trust=0 -DwarningAsError=true -j1 --stdin. Duration encloses process start and compilation, RSS resource.RUSAGE_CHILDREN in KiB.
'FibTotient301to600.all_separated' depends on axioms: [propext, Quot.sound]
exit 0 wall_s 48.26861524200649 peak_rss_kib 1670248

Stock submission candidate 950bd9c722890a117ed8041a102e1cce52ff9c21f7770aaf7e1cbc53e87237d0, 21950 bytes, exact OMAReductions import and exact registered target. This has NOT yet run the stock Mathlib checker. Native kernel replay here is the exact integer certificate, not the Nat.totient adapter. Unmodified official lint.py --code used connector-fetched file contents, blob 0b4b429aaa70dccf629d6c7b668659c8b2b2b995:
proof_bytes 21950 sha256 950bd9c722890a117ed8041a102e1cce52ff9c21f7770aaf7e1cbc53e87237d0
lint_source_sha256 a96b6f5b5b11804f68b2adcabd533e7a468b22a656eaeebee992ddc023c2be65
{"ok": true, "checked": ["/proc/self/fd/3"], "errors": []}
official_code_lint_exit 0

Independent Python replay: explicit Eratosthenes cutoffs, prime powers stripped from residual, rational arithmetic via Fraction, Fibonacci via fast doubling (not the Lean recurrence). It validates all 300 indices and independently reproduces every chosen cutoff and comparison direction:
PASS all 300 adjacent indices 301…600
cutoffs [(64, 125), (100, 63), (128, 26), (200, 36), (256, 16), (384, 18), (500, 5), (1000, 5), (2000, 4), (5000, 2)]
directions {'lt': 218, 'gt': 82}
certificate SHA-256 (n,cutoff,direction) a44fc79389e7dd7fcd60a5191a212e79332ad4dcb81bd7a8317b9ad1c33ebd0c
minimum relative endpoint separation (Fraction(9052012363495079848645571143142355944322604730806436635647351546086405745989402829189837474858667396331671426047697240125964108997239, 8911969754454878716046635920296329462028249838225105882305955953196800000000000000000000000000000000000000000000000000000000000000000000), 341, 100)
elapsed_s 0.053691

Extra result: all 300 separate unconditionally, so 75 indices filtered by prime/twice-prime premises can instead be covered as well. At the chosen cutoffs, 218 are increasing and 82 decreasing. No conclusions for all n, nonadjacent pairs, full original conjecture, or official acceptance. Two hardest rows n=365,425 use B=5000; all others use ≤2000. The global target is not proven.

Known prior numerical continuity: the user's previous bounded Python result through n=50000 already covered this interval numerically, but not this exact Lean H1 or the present kernel certificate. Distinguish independent replay from novel mathematical theorem in a submission.
