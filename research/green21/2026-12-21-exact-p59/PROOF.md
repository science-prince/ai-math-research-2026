# Exact 8-color witness for the prime arity-three Green21 H1

This is a finite instance of [Green21's modular H1](https://lefttosolve.com/p/Green21.green_21.variants.fox_kleitman_modular.R1.H1/agent.txt?format=txt), not the whole H1. The live TXT, retrieved by HTTPS at 21:34 UTC Dec. 20, stated the target is open and confirmed: \(p\) prime \(>9\); three nonzero coefficients with first coefficient 1; all nonempty coefficient subsums nonzero; every common nonzero coefficient dilate has positive canonical representative sum \(>9\); exclude monochromatic solutions in nonzero residues, **allowing repeated coordinates**. The task is to use a single number of colors for all such coefficient triples and primes. No official verifier ran and no PR was filed here.

## Exact instance

At \(p=59\), take \((a,b,c)=(1,16,55)\). The seven nonempty subsums modulo 59 are \(1,16,17,55,56,12,13\); none vanishes. The minimum sum of positive representatives over the 58 nonzero common dilates is 38, attained at dilate 12, where the residues are \(12,15,11\). These are the literal H1 input gates.

The forbidden equation is \(x+16y+55z\equiv0\bmod59\), or \(z\equiv15x+4y\bmod59\). Direct enumeration yields 3,306 ordered nonzero solutions and 3,306 distinct supports: **174 two-element supports** and **3,132 three-element supports**. It excludes no repeated-coordinate triple from the all-solutions test. No singleton support occurs since \(a+b+c=13\ne0\) in the field.

### Lower bound: 7 colors cannot suffice

Multiplication by a nonzero scalar carries solutions to solutions. Every nonempty independent set can therefore be dilated to contain 1, using the inverse of any one of its elements. Enumerate all such sets in increasing order past 1. When a larger value \(v\) is added, any newly forbidden support must have maximum \(v\). Reject the extension exactly when some forbidden support with maximum \(v\) has its other entries in the prior set. By induction this enumerates the full anchored independence census:

| size | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| count | 1 | 51 | 996 | 8,416 | 28,205 | 30,912 | 8,421 | 436 | 0 |

There are no larger sets by heredity. For example, an independent 8-set is \(\{1,2,3,6,7,13,17,45\}\). Every color class hence has size at most 8, and \(7\cdot 8=56<58\), so at least eight colors are necessary. The same census with only distinct three-element supports gives independence number 11, **not** the stronger claim for that different problem.

### Upper bound: an explicit coloring with 8 classes

The adjacent plain-text witness file lists eight classes; their concatenation contains every residue from 1 to 58 precisely once. Both the actual modular congruence and the partition are independently checked by the replay. Hence the exact chromatic number of this input is eight, and any uniform constant for H1 is at least eight. Neither conclusion gives unboundedness.

## Reproduction and boundary

Run python3 verify.py from this folder for a standard-library exact replay of the original congruence, the all-coordinate census and the explicit coloring (add --distinct for the more expensive distinct-only census). Also compile/run verify.cpp with g++17 for an independent pair-mask anchored census. Lean 4.33.1 source independently computes the input subset/height gates and upper-coloring witness and proves soundness of the anchored search **provided** its concrete Boolean certificate is discharged. That concrete lower certificate has not yet replayed in the kernel, so the numerical lower bound here rests on the exact Python enumeration. Dilating and converting the exact anchor result to a chromatic lower bound are the mathematical argument above, not an OMA theorem. The proof and files document the finite H1 instance only.
