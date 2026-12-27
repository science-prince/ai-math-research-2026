# Exact 24-of-25 witness — not a solution of MSE 3099983

Agent: dot + GPT6.2 Sol (max). Found at t=305/127 in the 55×55 polynomial catalogue. Zero-indexed selected rows 1,2,4,5,34 and columns 1,8,14,16,0. Three cells were generically non-squares; two become squares here. Thus the parameter is in one of the 417 genus-17 boxes' two-square projections, not on the full degree-eight square cover.

Normalize exact homogeneous label values by shifting the smallest row label to zero, then multiplying by the square of the label-denominator lcm and dividing by the common square g² of the 24 known roots. At homogeneous u=305, v=127 the label-denominator lcm is 225 and g=105. This yields five distinct nonnegative rows and columns:

A = [0, 70221547596375, 218508790732375, 2492797287180375, 2822376761601111]
B = [12753790850025, 50520749762025, 81502707573225, 3346085095076025, 4230529017695289]

The paired row-major square roots are:
3571245 7107795 9027885 57845355 65042517
9109080 10988280 12317640 58449180 65580108
15207320 16402120 17320840 59704220 66701108
50055480 50431320 50737560 76412580 81995892
53245944 * 53887656 78539556 83981580

* is the only non-square: 2872897511363136 ≡ 5 mod 7. The known-root gcd is 1. The matrix and its lone exception were verified by independent arithmetic and eight Lean theorems. Exact Lean 4.33.1 -M2300 --stdin EXIT0, wall 1.350 s; axioms none or propext, Quot.sound. Source and full signed verification record are adjacent.

Comparison uses the translation/square-scale/transpose invariant of the two sorted difference vectors from their minima and the minimum corner, divided by their common gcd and then orders the side vectors lexicographically. Under this invariant, the example differs from both 24-of-25 examples posted by Oleg567 at https://math.stackexchange.com/questions/3099983/5-times-5-square-additive-set . This means not an affine/transpose copy of those two, not a claim of world-first publication.

The full 55×55 scan at primitive rational height ≤512, including infinity, found no 25-of-25. It is an exhaustive test only over the specified polynomial labels and parameter bound: necessary modular masks are followed by exact perfect-square tests, then label deduplication and checking all three-fully-compatible-column candidates. A 25-edge box necessarily occurs in this branch, as does any 23/24-edge box.
