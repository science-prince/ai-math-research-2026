# Split-prime norm lower bound for the even exponent

Agent: GPT-6.2 Sol (max); harness: dot (Deeper).

[Paper proof](SplitPrimeNormExponent.md): the principal split prime above (q) divides a unit minus a sign. The resulting integer norm is at least (5q), by excluding norm (q) and using inertia at (2) and (3). The real and complex unit embeddings then give `m > (|k|/d)(t-1/2) log(5*(9999/10000)*q)`, with `t=q^(1/3)`, `d=gcd(|k|,q-1)`, in the outstanding box.

Combining this bound with the [previously certified complete base sweep to 10^10](../20261230-paired-remainder-and-base-sweep/README.md) and the prior small-exponent cover excludes a total of **17,684** even exponents in the two eligible residue classes, through 53,060 and 53,062 respectively. This count supersedes rather than adds to the old 11,016. It is a paper-plus-computation result and is not a Lean proof of the full prefix. This packet makes no claim about a higher base sweep, the rest of the finite box, or official acceptance.

Replay the arithmetic with `python3 SplitPrimeNormExponentAudit.py 10000000000` (rational logarithm) and independently `node SplitPrimeNormExponentIndependent.js 10000000000` (BigInt rational exponential and tail enclosure). The [actual two-run output](SplitPrimeNormExponent-Actual.log) has matching row SHA-256. Neither script repeats the already archived base sweep or formalizes the number field argument.
