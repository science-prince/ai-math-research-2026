# MO/MSE 3202090: finite covering of infinite exponent classes

[Original question](https://math.stackexchange.com/questions/3202090/prove-there-is-only-one-solution-to-the-diophantine-equation-pn-p-qm-q). This is an integer certificate procedure on the **cubic branch**, not Lean, not an official solution. Neither the uniform bound nor previous exponent exclusions enter this computation.

**Claim for any successfully verified half-open interval [lo,hi).** Let q be an odd prime in the interval. For p>q an odd prime and m>1, p³−p=q^m−q has no solution except (p,q,m)=(13,3,7). Unbounded m.

* If m≤3, monotonicity excludes equality. If 3|m, q^m is a cube strictly between (p−1)³ and p³, impossible.
* If m=6k+1, k≥1, use the factorization in the MSE answer, correcting the typo by writing t=q^k. The prime p divides q(t−1)(t+1)(t²−t+1)(t²+t+1), so p≤t²+t+1. Also p³>q t⁶. Thus q<(1+1/t+1/t²)³. For t≥4 the latter is ≤(21/16)³<3. For t=3 one has q=3,k=1 and p=13 is the unique positive solution greater than q by substitution and strict monotonicity.
* This leaves m≡2,4,5 mod 6. For m even, p³−p≡0 mod 8 while q^m−q≡1−q mod 8, so require q≡1 mod 8.
* For any auxiliary prime ℓ, q^m−q mod ℓ must lie in the image {i³−i mod ℓ:0≤i<ℓ}. For m>0 this depends only on m modulo ℓ−1 by Fermat (if ℓ=q the value is always zero). In particular using the entire image, not just its values at primes, cannot create a false exclusion.
* Start at period 6 with the surviving positive representatives 2,4,5. Each new period L is a multiple of the old period D. Replace each surviving e by **all** e+jD≤L for j≥0, then filter using all newly available auxiliary primes 5≤ℓ≤5000 with ℓ−1 dividing L. Thus each genuine m retains a representative at every stage. No surviving representatives implies no such m, without testing any candidate p or placing any upper cutoff on m.

## Reproducibility

    g++ -std=c++17 -O3 -Wall -Wextra cover.cpp -o cover
    ./cover 3 1000000
    python3 verify.py 3 100000

The C++ program processes a half-open interval [lo,hi), 3≤lo<hi≤1000000001. It prints the first unexplained residue per unresolved q and exits 1 if there is any. In this case no full interval claim should be made. Exit code 2 denotes invalid arguments or broken period divisibility. Successful exit with unresolved=0 is the criterion. Distinct half-open intervals can be concatenated. Only the endpoint primality sieve uses memory proportional to interval length (one bit per integer). No large examples are claimed without separate run logs.

The implementation does depth-first lifting; m is always positive and never a multiple of 6. The largest period is 6983776800; exponents, progression indices, sieve starts and cube products use uint64_t. For elementary modular exponentiation all products are below 5000² and fit unsigned 32-bit; the small-prime lookup tables use positive representatives 1..ℓ−1. Segmented sieving begins at max(d²,ceil(lo/d)d), so a prime is not incorrectly crossed out. The separate Python verifier uses trial division on q, breadth-first lists, and direct arbitrary-precision modular powers at the representative (no compressed table or fast custom modular-power code).
