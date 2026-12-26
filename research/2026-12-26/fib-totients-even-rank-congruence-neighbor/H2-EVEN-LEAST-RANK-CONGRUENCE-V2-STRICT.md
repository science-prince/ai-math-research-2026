# Kernel verification of the conditional signed congruence

The earlier strict scalar proof has been connected to two candidate-shape theorems. When r=2k and the prime first appears at r, its half-index does not divide; assuming r divides the indicated neighboring index and that neighboring Fibonacci scalar has the indicated Frobenius sign:

* Split (+1) gives p=1+rj for odd k, and p=1+2rj for even k.
* Nonsplit (−1) forces k even and gives p=r−1+2rj.

Both exact open-proof declarations passed Lean 4.33.1 under trust=0, warnings as errors, 3.4312 s, peak RSS 2,192,288 KiB, and no guard or diagnostics. Both audits contain only propext, Classical.choice, and Quot.sound. The exact previously verified scalar module was checked by digest and used as dependency. Application of these two theorems to all genuine primes still needs the neighbor-scalar/Frobenius-sign bridge compiled in the final workflow. There is no new finished comparison, hosted official verdict, or change to the 15,075 strict distinct count.
