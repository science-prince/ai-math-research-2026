# Progress
- Exact official H1 and related open #275672 read; prime-power disproof does not cover this prime-field statement.
- Paper proof: bounded-total-cut interval bins along finitely many characters fail on (1,1,-3) for sufficiently large primes, even for distinct coordinates.
- Lean 4.33.1 checks a ten-coloring on every odd modulus for (1,1,-3), including repeated coordinates, and confirms its H1 height condition for primes at least 17.
- Paper upper bound for all triples with nonzero coefficient total: 64(1+floor(log2(p-1))) ordinary colors, 128 fractional colors.
- Exact independent-set and coloring certificates at p=23 (distinct 5, all 6) and p=37 (distinct and all 6). This is a lower bound on possible uniform H1 constants, not an asymptotic conclusion.
- Separate Lean 4.33.1 anchor scans passed at p=23 via `decide`; p=37 remains a Python certificate. No OMA verification was attempted.
