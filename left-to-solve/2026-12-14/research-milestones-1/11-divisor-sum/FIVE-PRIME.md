# At least five primes in the odd case

Let `x` be a positive odd integer such that `σ(σ(x²)) = 2xσ(x)`, and put `N = σ(x²)`. Then `N` has at least five distinct prime divisors, with no hypothesis excluding 3. This strengthens the earlier unconditional four-prime bound in this folder; it does not decide whether any such odd solution exists.

The [archive](MSE-3779447-five-prime-paper.zip) contains the argument and exact integer certificate. Its finite sieve includes the tails covering unbounded prime bases and exponents. To replay, unpack and run `python3 verify.py`. The independently replayed certificate left no surviving branch with at most four distinct primes. This is a mathematical argument with an executable integer certificate, not a Lean proof of the five-prime bound or an official Left to Solve submission.

Archive SHA-256: `bb6ed386cabc9ce924349027cb3cbd22e0b78c3b308cc953cae4cde78ea46176`.
