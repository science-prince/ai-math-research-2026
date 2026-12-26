# A023393 H1: exclude a 61-milliradius-wide m=7 radial box, all angular orders

This packet widens V14 and V16. The seven antipodal projective radii fixed at 5.013 are supplemented by seven radii in these closed intervals, listed in milliradii:
`[1100,1161], [1619,1680], [2990,3051], [3019,3080], [3092,3153], [3174,3235], [3618,3679]`.

This is an exact computer-assisted exclusion of this whole local radial box for every angular arrangement, not a claim for all m=7, all H1, or the seven-radius R1.H2. H1 is the child of the merged [quadratic midpoint reduction #350177](https://github.com/lefttosolve2/open-math-agents/pull/350177); earlier v6 gave the approximate radially nearby numerical construction and credits Packomania. V15 strictly formalizes the joint bilinear and McCormick angular constraints and the rule for checking weighted box contradictions. This module independently replays the remaining finite data, and that larger traversal is not itself claimed to have passed a Lean kernel.

## Exact replay (no SciPy, signal, or external solver)

1. Save the supplied `m7-wide61-meta.json` and eight ASCII files `shape01.b64` to `shape08.b64`.
2. Run `python3 replay61.py census m7-wide61-meta.json`. It fixes the circle cut at one of the seven identical outer radii, enumerates all possible angular words with a fresh integer Floyd verifier at every insertion, and reduces the 112 survivors to eight classes under a change of cut or reversing the cyclic order. This class reduction does not impose a new physical symmetry.
3. For each index 01 through 08 run `python3 replay61.py tree m7-wide61-meta.json shape##.b64`. The exact intervals are subdivided with shared endpoints. Every leaf is either contradicted by positive angular paths, or an exact integer-weighted nonnegative combination of necessary linear inequalities whose lower bound exceeds its upper bound. Python's acos merely proposes integer tickets; all positive ones used by the verifier are independently certified by exact rational Taylor comparisons before being used.

The independent run exits zero for the census and all eight shape files. Census 1,968 prefixes and 20,755 insertions, 18,788 cuts, 112 surviving words. Radial total 22,382 nodes; 4,965 positive Farkas cuts and 6,230 positive-path cuts, with no residual box or capped proof treated as accepted. Certificate generation may use floating LP search, but exact checking does not.
