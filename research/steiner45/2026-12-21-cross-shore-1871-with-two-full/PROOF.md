# MSE 263131: 1,871 blocks while retaining two complete ordinary stars

**Partial packing, not a Steiner-system solution.** The same 1,871-block
size as the first R40 witnesses can be achieved together with two
completely covered ordinary five-star families. The other six families
are partly covered. We certify two independently based examples (R37
central cases 12 and 20). Both use the same 899-block starting bases
and replace all ordinary-star selections rather than keeping the older
1,385-block packings frozen.

Take the 27-point regular part \(R\) and two 9-point shores \(X,Y\). An
ordinary \(X\)-star block with 5 in \(X\), \(4-i\) in \(R\), and \(i\) in \(Y\)
meets an ordinary \(Y\)-star block with \(j\) in \(X\), \(4-j\) in \(R\), and
5 in \(Y\) in at most
\[
 \min(4-i,4-j)+i+j=4+\min(i,j).
\]
Thus all opposite-shore pairs with \(i=j=1\) are automatically compatible,
including all their translates; the supplied finite-set lemma gives the
stronger statement for \(\min(i,j)\le 1\). On each shore, first complete
one ordinary family by covering the 36 exterior points with nine
compatible representative 4-sets. Then maximize the number of additional
compatible orbits from the remaining anchor families within that shore
without fixing which families receive the extra orbits. Try multiple
complete-family seeds; combine opposite shores. This is a constructive
heuristic, not a maximum search or impossibility certificate.

The resulting two packings contain exactly 36 new length-27 block orbits
each, have **1,871 blocks and 157,164 distinct 6-subsets**, and retain both
original 9-point shores, all 6 double-duty orbits (162 blocks) and all
12 stabilized-star lift orbits (324 blocks) of their respective bases.
They cover all **1,347 nonfree** and **1,296 stabilized five-star
obligations**. The literal, independently checked ordinary counts are:

| Ordinary anchor mask (family size 972) | Case 12 | Case 20 |
|---:|---:|---:|
| 10603200512 (X) | 324 | 216 |
| 12213813248 (X) | **972** | **972** |
| 12482248704 (X) | 324 | 324 |
| 12616466432 (X) | 324 | 324 |
| 5428838662144 (Y) | 324 | 324 |
| 6253472382976 (Y) | 324 | **972** |
| 6390911336448 (Y) | **972** | 324 |
| 6459630813184 (Y) | 324 | 432 |
| **Total** | **3,888** | **3,888** |

Compared with R39's preservation of two full families and seven extra
orbits (1,574 blocks, 132,216 covered six-sets), the joint redesign
preserves two complete families and covers eighteen further ordinary
orbits spread over six further families, adding 297 blocks and 24,948
six-sets. The full 96,965-block Steiner target remains open; no third
family is claimed complete.

### Checking

`python3 verify.py` reconstructs the action, all 1,871 blocks and all
157,164 distinct sixes independently of the search. It checks the eight
family counts and both classes of preserved obligations. The pinned
R37 input coefficients have the same provenance as in the first R40
bundle: `verify.py` SHA-256
`6488e7e2876092eed195aa525065b2a62a3a3d720cdd11712425111c5641d23c`,
`verify_lifts.py` SHA-256
`8e023a4c7ded1844a6a5f2274120d4c553f3bd73b64bc49b911b24d7c1224b89`.
`CrossShore.lean` passes the Lean 4.33.1 kernel with Mathlib for the
overlap lemma. The literal packing is Python checked, not claimed
kernel-certified. The official existence declaration is not proved.

For optional extraction: `g++ -O3 -std=c++17 search.cpp -o search`, then
`python3 verify.py --emit 12 | ./search 1 80` (or use case 20).
