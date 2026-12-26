# Verified exact lower prime list by bounded trial division

V9 verifies the eleven listed lower primes for the difficult n=29,204 residual. It uses the exact 1,450-fuel trial-division algorithm and soundness proof already present in V75, not reducibility of the default Nat.Prime instance. The proof transfers the computed successful flags into actual primality for every member of the exact list.

Strict Lean 4.33.1 --trust=0 --threads=1 EXIT 0, 4.428 s, peak 2,254,724 KiB, no diagnostics or guard. exactTrialKeys was axiom-free, and keysPrime used just the standard trio. The compiled 129,256-byte module's SHA-256 is c32f10dc3ca83c13463efdf09fb1ef68411626445bb63e1021e254e9fd437a82. This prerequisite does not prove the old small-coprime gate, comparison, or any new H2 case.
