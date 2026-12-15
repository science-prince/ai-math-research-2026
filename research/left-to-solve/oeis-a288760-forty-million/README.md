# A288760: 40,414,560 distinct sixth-round outputs

**What is proved.** `Forty.lowerExact` proves, with no hypotheses, that the
length of an explicit duplicate-free recursive list over Lean `Rat` at
round 6 is at least **40,414,560**. `Forty.lower` constructs an injection
from `Fin 40414560` into *any* realisation of the rational generation
rules. An untrusted search supplied compact witness data; Lean checks the
operations, strict order, tag identities and injection itself. The 40 million
values are not inserted as a list, and no part of the proof depends on the
Python census.

The source question is [OEIS A288760](https://oeis.org/A288760), with
[Left to Solve statement](https://lefttosolve.com/p/oeis-a288760). The
official statement matched Git blob
`82e7b096c2566f43ba26e392caaa0bcf0e927bff` at the last archived read.
Credit: Markus Sigg for the proposed value, Sudharsan Rajendiran for the
formal statement, and the upstream fifth-round and sixth-round computations
credited to kenja-b, perturbedmuffin, and diptobiswas in the official R1.
The lower-bound construction here is a separate argument; no priority claim
is being made.

**Not proved.** This is a global lower bound, not an equality, not the
boxed or unboxed R1 census, not the Mathlib/Finset adapter, and not an
accepted submission. The existing numerical estimate of 451,572,162 is
not used. No assumption on the total size of stage 5 is needed.

## Idea

At each round, take every nonnegative sum, difference, product and quotient
of two values from the previous round, starting at {1}. Division by zero in
Lean has value zero; zero would already occur as 1−1 at round 1 and x−x at
every subsequent round. `Exact.lean` defines this recurrence and proves its
membership characterisation and duplicate-freeness.

Take K = (127!)³. Call a positive coordinate *smooth* here when it divides K.
Use only inputs whose indicated numerator and denominator have positive
integer witnesses, not necessarily reduced. Choose 422 anchors yᵢ = aᵢ/bᵢ
from round 5 with labels pᵢ satisfying

* pᵢ > 1, the pᵢ are strictly increasing, and gcd(pᵢ,K) = 1;
* pᵢ divides aᵢ, with aᵢ/pᵢ and bᵢ smooth.

The labels actually found are primes, but the proof does not require
primality, or even pairwise coprimality of distinct labels.

Let X consist of 29,295 positive smooth round-5 inputs found by the search.
Use four scale factors r, keeping each distinct smooth value z = r·x at its
first occurrence only. For a retained z, it is legal to use anchor i only
if **yᵢ/r is itself reachable in round 5**. This final condition is crucial:
z need not be a round-5 input. One round of division gives

    z / yᵢ = x / (yᵢ/r).

The search chooses one yᵢ per label which maximises the usable prefix of
the four scales. The proof checks each retained input and every allowed
scaled anchor directly. It does not require proving maximality.

| r | new smooth z | usable anchors | quotients |
|---|---:|---:|---:|
| 1 | 29,295 | 422 | 12,362,490 |
| 7/9 | 20,004 | 198 | 3,960,792 |
| 1/9 | 13,812 | 165 | 2,278,980 |
| 5/9 | 12,442 | 129 | 1,605,018 |

**Why nothing collides.** For z = u/v the forward quotient is
u·bᵢ/(v·aᵢ). Its numerator is coprime to every label. If two such
quotients are equal, cross multiplication forces pᵢ to divide pⱼ, by
cancelling factors coprime to pᵢ. Conversely pⱼ divides pᵢ. Thus i=j by
strictly increasing labels. Cancelling the common anchor now forces the
same z. The retained z values were sorted and checked strictly increasing
once. Finally, reversing the input pair gives the reciprocal. A forward
quotient cannot equal any reciprocal: otherwise its nontrivial denominator
label would divide a product of two numerators coprime to it. Thus the
20,207,280 forward quotients and their reciprocals give 40,414,560 values.

## Replaying

Use an unmodified Lean 4.33.1 toolchain with `lean` and `leanchecker` on
PATH and Python 3. No Mathlib, network, plugins or downloaded tables are
needed. In a fresh copy, run `python3 replay.py`. This script compiles
each module strictly, then calls the standard Lean kernel replayer for
each of them separately to keep peak memory modest. It fails if a command
fails. `Bound.lean` prints both axiom sets. The optional `python3 census.py`
regenerates stages 0–5 independently using only Fraction and integer
arithmetic. It is an experiment only, not part of the proof.

- `Reach.lean`: packed witnesses, soundness of the operations, four input
  layers and bridge to Lean rationals.
- `Tags.lean`, `Blocks.lean`: anchor tables, exact per-scale reachability
  links, check functions and composition of sorted weighted blocks.
- `Part0.lean`–`Part7.lean`, `All.lean`: packed 21-bit instructions;
  each records one fifth-layer operation and a two-bit scale. The kernel
  checks smoothness, order, weights and joins, not hashes of the result.
- `Lift.lean`: tag cancellation, disjoint orientations and injectivity.
- `Exact.lean`, `Bound.lean`: duplicate-free stage semantics, inclusion
  and cardinal lower bound.


