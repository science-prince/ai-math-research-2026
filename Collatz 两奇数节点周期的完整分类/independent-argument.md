# Independent argument recorded before reading related proof bodies

Fixed goal: for m,n,a,b positive natural numbers,
3m+1=2^a n and 3n+1=2^b m if and only if (m,n,a,b)=(1,1,2,2).

Assume m≤n by swapping the two equations if necessary. If m≥2, then a≥2
would imply 4n≤3m+1≤3n+1, impossible. Thus a=1 and 2n=3m+1.
If b≤2, then 3n+1≤4m, which together with 2n=3m+1 is impossible.
If b≥3, then 8m≤3n+1; hence 7m≤5, again impossible. Consequently m=1.
Now 2^a n=4. If a=1 then n=2 and the second equation says 2^b=7,
excluded by b≤2 or b≥3. Otherwise a≥2, so n≤1 and positivity gives n=1.
Both equations now give 2^a=2^b=4, forcing a=b=2.
The converse is direct substitution.

The accelerated odd Collatz map sends an odd m to an odd n when
3m+1=2^a n for its positive number a of halving steps. Every cycle with
one or two odd nodes therefore supplies these two equations (repeat the
single node twice if necessary). The classification excludes distinct
two-node cycles. It makes no assertion about cycles with three or more
odd nodes, divergent trajectories, or global convergence.

Contribution intended: an independent formalization of this known elementary
result. No mathematical novelty, priority, or first formalization claim.
No prior Lean proof body was used to write this initial argument and Proof.lean.
