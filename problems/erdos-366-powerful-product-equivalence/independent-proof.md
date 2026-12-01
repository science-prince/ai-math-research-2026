# Independent proof record

Worker: admin4-20261201-005. Only problem: Erdos366.erdos_366.R1.H1.R1.H2.
Created before reading any existing proof of this precise target.

For a prime p put a=v_p(n), e=v_p(b), f=v_p(q). Squarefreeness gives e in {0,1}.
Since bq divides n+1, gcd(n,bq)=1; thus a=0 or e+f=0.
The exponents in bq and bq² are e+f and e+2f. For every natural k,
e+f=0 or e+f>=k is equivalent to e+2f=0 or e+2f>=2k-1,
where subtraction is natural-number subtraction (k=0 gives threshold zero).
Consequently k.Full(n*b*q) iff k.Full(n) and (2k-1).Full(n+1).
Taking k=2 proves the site's exact H2. No existence claim follows by itself.

Candidates inspected: Erdős 1160 group-count domination (rejected: category/group
classification infrastructure is too extensive); Erdős 366 (selected immediately
after its API exposed this arithmetic equivalence). A filename-only search for
Straus references did not lead to reading a third candidate statement.

The contribution is an independently written formalization of this elementary
valuation equivalence and its arbitrary-threshold generalization. No claim of
new mathematics, or of solving the original open problem, is made.
