# Smaller exact cutoffs for the 454 already numerically checked H2 residuals

For each frozen residual the orientation and exact known lower prime support through its previous cutoff remain fixed input. For B congruent to 1 modulo 4, B≥1001, clip both previously available prime sets at B and use the exact kernel-friendly small-integer margin

    B A^d − (B+d c(B)) D^d,
    c(B) = floor(100 floor(7m/10) / floor(log2((B+1)^100))),
 
where m is the lower-bound Fibonacci index, A and D include the tight prime-front numerator and denominator products and fixed rational Fibonacci ratio factors, and d=2 or 4 according to parity. This is the same inequality used by the verified strict higher-cutoff proof adapter on its certified rows.

On each range of B values between prime-support changes, A and D are fixed and c(B) is nonincreasing. If A≤D, no cutoff in that range can pass. Otherwise the margin strictly increases, so the first positive cutoff is determined by exact integer bisection. Check each range in increasing B order. Afterwards one can shorten the upper prime list to the first prefix that continues to pass; the lower support is always complete at the chosen cutoff. Recompute all candidate ranks with the new cofactor rather than reusing a rank list that could have changed.

All 454 frozen cutoffs decrease. Exact inherited raw arithmetic-progression slots were 911,385; after recalculation they are 681,636, a 25.2% work proxy reduction. This is not a Lean runtime measurement and does not add any verified H2 cases. Lower cutoff can trade a longer upper-front list for fewer tail candidates, so it is not a universal optimal implementation choice.

A second program independently creates Fibonacci values by linear recurrence and small primes by Eratosthenes. It exactly verifies the clipped prime lists and independently scans every allowed smaller cutoff for prospective markers 5732, 5765, 5935, 5984, 6110 and 6159: 43,392 smaller cutoffs failed. No new Lean or official verdict is implied. In particular n=5935 drops 150001→107777 and 5474→3922 raw positions; n=6159 drops 12001→5385 and 1176→466. This is a deterministic refinement of the earlier size-compatibility approach, credited to @bigdegenenergy.
