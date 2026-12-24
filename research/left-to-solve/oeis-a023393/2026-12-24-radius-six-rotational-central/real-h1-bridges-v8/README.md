# Formal H1 bridge for antipodal 28-center disk packing

This strictly checked checkpoint proves the following without relying on the computer-assisted searches:

1. Radial normalization at a threshold at least R−4/R preserves separation at least 2 and antipodal symmetry. Complete real-coordinate theorem, including radius zero and endpoint cases.
2. The exact coordinate payload of H1 (for the proposed A023393 reduction R1.H2.R2) projects to ordinary polar angles on [0,π] whose paired directional cosines satisfy both signed squared-separation constraints.
3. Any such normalized 14-axis configuration must have between **3 and 7** saturated radii at 5.013. The closed radius bands [1,2.576] and [2.576,4.216] can hold at most 3 and 8 axes, respectively, by exact cubic/half-angle cosine inequalities and a sorted cyclic gap argument. Eight saturated axes are excluded by the same strict cyclic argument at π/8. This discards five or more cases of the H1 witness logically, not by replay, while leaving cases 3,4,5,6,7.
4. An integer lower-angle tick from the endpoint squared-distance inequalities transfers to both real directed gaps on the projective circle. This uses only the quadratic cosine lower bound at a conservative rational upper value of π.
5. A valid assignment dual certifies an angular impossibility independently of the Monge argument; the sorted circular order may include ties. Positive cycles for the difference constraints or the stated Floyd insertion test also imply infeasibility.

Re-run each .lean input independently using Lean 4.33.1 --stdin --threads=1 --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true with the cached Mathlib imports. All reported axioms are the common allowed three. These are subject-specific improvements and verified bridges, not yet a kernel proof of the remaining radial enumeration or a solution of H1/H2.
