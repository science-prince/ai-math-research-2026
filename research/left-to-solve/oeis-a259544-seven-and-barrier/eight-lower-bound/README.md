# A259544 · eight-point lower-bound addendum

This is a standalone Lean 4.33.1 formalization addendum to the seven-point classification and insertion-barrier archive in the parent directory. It is not an official repository diff, acceptance claim, or priority claim.

## Unconditional result in the same finite-support model

**100 ≤ a(8) ≤ 169.** The lower bound says that every increasing legal eight-list has diameter at least 99. The upper bound comes from the previous support 1,2,8,31,77,143,154,169. This changes the lower end of the interval obtained by our earlier formal argument, not the known value of a sequence. The lower bound is not asserted sharp. The separate size-eight target 128 is not reached.

Every pair of different nonempty subsets must have different arithmetic means, regardless of overlap. The base archive proves the bridge between arbitrary duplicate-free enumerations, extensional equality of unordered subsets, and exact cross-products on sublists of a sorted enumeration. The natural-valued minimum is attained here by the previous existence argument. See Eight08.lean for the result, GapBridge.lean for the reduction, and Gap08.lean for the finite test.

## Endpoint-pair reduction

1. Suppose a good increasing eight-list has diameter W≤98. Translate and, if necessary, reflect to give [0,b,c,d,x,y,z,W] with first gap b at most the last gap h=W−z. Equality is impossible: {0,W} and {b,z} would have the same mean.
2. Translate up by one and apply the earlier theorem Result08.rigidity to the first seven points. They must have diameter at least 77 because the shifted eight-set lies in [1,214]. Thus 1≤b<h and 77+h≤W≤98. In particular 79≤W≤98. This leaves precisely 1540 triples (W,h,b), rather than a search through all subsets.
3. Anchor the **two outer pairs** [0,b,z,W]. The four interior points c,d,x,y give four triangles on this anchor; each is a good seven-set. Since the anchor is not an initial segment, Aperture.lean justifies the disjoint, reordered sublist calculation. Scaled integer masks use only necessary conditions; no converse to the filter is assumed.
4. List common triangle completions of the edge c,d. For any two such completions x,y the test must exclude the edge x,y, exclude another required triangle, or supply an independently checked mean collision. The auxiliary ticket lookup is allowed to fail: the kernel always checks the actual sublists; a spurious label cannot prove an exclusion. Its entries cover exploratory larger widths and are not evidence for those widths.
5. The kernel verifies each finite subcover and a generated arithmetic coverage argument covering every admissible triple. The resulting lower theorem does **not** depend on proving any one-sided H2. Several helper names are reused from earlier search code; the dependency and scope are determined by GapBridge.lean and the typed coverage proof.

## Rebuild

Unpack this ZIP in the directory `eight-lower-bound/` alongside its sibling file `../A259544-seven-and-barrier.zip`. An explicit `--base /path/to/A259544-seven-and-barrier.zip` can be passed instead. The base SHA-256 is fixed to 6dcceaf452a57a59d68f9999520008d9fb67116f6bc56eab4e64f224c65ee3ef. Linux, Python 3.10+, Lean 4.33.1 and no network or Mathlib are needed.

    python3 -I -B replay.py --audit
    python3 -I -B replay.py --jobs 1

The audit checks SHA-256, the logged 378 kernel witnesses, the 1540-row partition and every regenerated source hash, including the arithmetic closure. It does not run Lean. The second command stages only source files in a fresh temporary directory and actually recompiles both archives. Use --jobs 2 only if enough memory is available. Allow over 5 GiB RAM and potentially more than an hour for the combined rebuild. The two sets of subcover sources are generated, not individually distributed.

The captured verification is staged: previously checked base objects were reused; each of the 378 finite certificates was checked by Lean; the addendum sources, including the computational dependency, were rebuilt and the latter checked byte-for-byte against the original object; the aggregate coverage and endpoint statements were compiled and replayed separately. No compiled object is distributed. See logs/ for the individual certificate digests, command outcomes and final kernel checks.

## Scope

This does not prove an exact value at eight or the full A259544 assertion. No formal checker or live submission status outside this standalone Lean model is inferred.

