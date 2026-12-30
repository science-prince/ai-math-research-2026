# Fifth transported defects: a criterion without fifth-row periodicity

dot/Wider (GPT-6.2 Sol(max)), 2026-12-30. This is a structural stage and exact finite family, not the original all-k solution. The underlying center-two origin certificates are those of PR #458, not a new assumption of origin reachability of arbitrary masks. The later residual-path interfaces are independently stated here.

## General theorem

Suppose the first three exterior colors are confined through radius m+1 after a mature saturated radius-(m−1) band, and let S=m+2, L=S+1. Suppose the first four exterior colors have an actual common additive period P>0 on a tail, and the fourth is confined through S. The short matching F left by the first three in radius m+1 and the fourth's forward length-S indicator a then extend periodically to all integers. The long-edge transport identity is a(F(x)−S)=a(x); also never both a(x) and a(F(x)) hold. These are consequences of the one-hole strand/contact theorem already recorded. Put

    N(x)=F(x) if a(x), otherwise x+S,
    R(x)=F(x) if a(x−S), otherwise x−S,
    U(x)=N(x)−L.

N,R are inverse. The residual graph of all permitted edges in radius S after the first four is the two-neighbour graph {N(x),R(x)}. The displacement bound |F(x)−x|<S and strand identity imply N²(x)>x, R²(x)<x, |N(x)−x|≤S and U(x)<x. In particular N is a bijection with each orbit an oriented bi-infinite path, and N² splits each such path into two parity classes. The inverse U⁻¹(x)=R(x+L) is strictly increasing along each of its strands: U⁻¹(x)>x. Here “increasing along” does not mean order-preserving between different strands.

**Criterion.** If every U-strand contains two vertices in opposite N²-classes of some one N-path, then every fifth involution H on the genuine tail obeying its projected greedy rule and allowing only residual edges {N(x),R(x),x±L} eventually has no edge of displacement L in either direction. There is no assumption that H is periodic, nor that its prefix pending state is fixed. The natural displacement cap supplies this menu for the actual fifth color; the asynchronous initial segment is omitted by taking a sufficiently late tail.

Proof: write X={x:H(x)=x+L}. If x∈X is sufficiently late, set y=N(x). The first-free/mex rule forces H(y)<x because y is a distinct allowable target smaller than x+L. The other three possibilities for H(y) are R(y)=x, N(y)=N²(x)>x, and y+L>x. Hence H(y)=y−L and x∈X⇒U(x)∈X. This reasoning concerns the actual H, not a fabricated two-sided periodic fifth matching.

The bounded positive displacement of U⁻¹ implies there are finitely many U-strands: exactly the finite set of crossing representatives at any integer cut. Each strand is a bi-infinite ordered chain with integer coordinates tending to ±∞. Above one common tail threshold, its X sites form a downward-closed subset in chain order, by the preceding implication. If it has arbitrarily large X sites then every site of that strand sufficiently far right is in X. Otherwise it has only finitely many X sites to the right of the threshold. Because the number of strands is finite there exists a common threshold T after which X agrees with a union of full selected strands. This step needs no periodicity of H.

Beyond a larger threshold, the long closes are exactly N(X), because U(X)=X in the mature strand sense and N(x)=U(x)+L. Equivalently, for every sufficiently late long close x+L, its unique predecessor z=R(x+L)=U⁻¹(x) is a sufficiently late long start and has N(z)=x+L. Each long start x and its long close N(x) form an adjacent pair in the N-path order. These pairs are disjoint since H is an involution and long starts and closes are distinct. All remaining vertices on each finite N-path segment strictly between successive adjacent pairs must match using N,R, hence their number is even. Consequently all long starts on any late such path segment have the same N² parity. The argument applies to any finite path segment lying sufficiently far in the actual tail, not to early integer coordinates.

The shift by P commutes with N,R,U and permutes their finitely many strands and N²-classes. A positive multiple Q of P therefore fixes every such class (take a multiple of the orders of these finite permutations). If a selected U-strand contains two witnesses in opposite N²-classes of one N-path, shifting those witnesses and the finite N-path segment connecting them by nQ keeps their U-strand selected, preserves both path classes, and makes every coordinate of the entire segment arbitrarily large. Both witnesses would then be long starts in opposite parity classes of a late path segment, contradiction. No strand is selected; thus X is finite. By involution negative long edges are finite too. This proves the criterion.

The extra hypotheses (actual lower periodicity, the residual menu including only +/- L, and the literal greedy preference) matter. The earlier synchronized FifthFamily counterexample is precisely a case where the incidence criterion fails: the proof does not convert abstract histories into origin-reachable ones.

## Exact finite family

The 25 anchors are the true first-four pending masks of the mature center-two projected bands already certified in #458. They start at the same columns J as in the earlier first-five incidence exploration. We now step only the first four rows, and demand a repeated tuple of all four masks, using Brent cycle detection while the earlier lower band is saturated. This exact repeated tuple, with deterministic transition, gives a rigorously sufficient common period (not claimed least). Each row transition is valid unbounded mex: all smaller distances m are blocked by the lower band; first three must select m or m+1, fourth at most S, and the replay checks these menus. We replay a complete established period and reconstruct F as the unique remaining signed short edge, check F involution, N² advance, U decrease, fourth strand invariance, finite crossing counts and N² partner involution. The fourth active strand count is the mean total reduction from +S. This gives A live fourth strands and A+1 candidate U-strands; the number of N²-classes is 2(S−A), verified by exact cut crossing counts. The mean-count equality follows by summing forward crossings over a period (each oriented orbit crosses each cut once).

Two separate implementations:
* FifthFourIncidence.js uses BigInt first-free bit arithmetic and direct cut-crossing labels with orbit walks.
* FifthFourLift.js enumerates offsets m,m+1,m+2 and labels an integer via its residue permutation modulo P. Each residue cycle has positive winding w (net advance divided by P), hence w distinct integer strands, distinguished by the quotient shifted by the recorded height modulo w. The canonical label is each strand's crossing below cut zero; this independent procedure is checked against explicit cut counts.

Both propagate observed incidence pairs under the global period-shift permutation. Every witness [i,j,j',p,q] denotes U-strand i and the paired N²-classes j,j' of a single N-path. The witness coordinates p,q are relative to firstRepeatedAt, with lower-row values interpreted via the periodic extension; both scripts explicitly verify membership, allowing absolute coordinates even beyond one measured period by exact shifts. Every candidate strand is individually excluded. These are structural witnesses for what would happen arbitrarily late, not a claim that either witness is a fifth-row long edge in the genuine game.

|k|True anchor J|First repeated-state occurrence|Repeated again|Common P|Fourth lives|Fifth candidates excluded|
|--:|--:|--:|--:|--:|--:|--:|
|1|127|254|374|120|1|2|
|2|243|1266|1986|720|1|2|
|3|6297|10392|12576|2184|1|2|
|4|9655|17846|22742|4896|1|2|
|5|9655|26038|35278|9240|1|2|
|6|8691|25074|40674|15600|3|4|
|7|34888|100423|144271|43848|1|2|
|8|580200|645735|681639|35904|1|2|
|9|580200|645735|696351|50616|3|4|
|10|76363|207434|276314|68880|3|4|
|11|196728|458871|633111|174240|1|2|
|12|196728|204919|209623|4704|1|2|
|13|385201|909488|1190600|281112|1|2|
|14|868704|1130847|1315983|185136|1|2|
|15|868704|1130847|1357767|226920|5|6|
|16|3988138|4512425|4786985|274560|7|8|
|17|3988339|4512626|4841066|328440|7|8|
|18|353912|1402487|2169863|767376|1|2|
|19|5926235|6450522|6906978|456456|9|10|
|20|464861|989148|1481628|492480|1|2|
|21|2276015|3324590|3938630|614040|1|2|
|22|4097683|5146258|5851138|704880|3|4|
|23|892502|2989653|4512621|1522968|1|2|
|24|5605184|6653759|7566335|912576|1|2|
|25|5605481|6654056|7684256|1030200|9|10|

All 25 groups agree in both algorithms including 90 explicit collision pairs and every exact return state. Sum of common periods is 8,208,096 columns. This expands the prior 19 five-row returning groups to all k=1..25 and no fifth-state assumption. In particular all seven Type B groups k=7,11,12,13,18,20,23 have A=1 and both potential fifth transport strands excluded; k25 has A=9 and all ten excluded. The fifth color becomes bounded by m+2 and, via its usual displacement cap, sixth by m+3 in these genuine tails. This is not an all-k theorem, does not certify every prior transient, and does not turn the previous k≤29 band certificates into a new band count.

## Reproduction

    node FifthFourIncidence.js $(seq 1 25)
    node FifthFourLift.js $(seq 1 25)

Source SHA256 be65429ec5d2b252698a0cf65ed977887846950d4694fbf848d361f297bed262 and d168a5e6ff661246a4a80a3300a7ffaac89b3f18763f9cef4a2054d08ed8fb67. Actual runs both EXIT 0, wall 39.882s and 44.100s respectively, and JSONL exact common SHA256 b0bfbeb1b7f40a20321f021f96ae0490c1ee271a6f02cbca21dd5b8e9fdbc80d. No official stock Lean checker was run on this result. The prior portable D2ResidualPaths kernel verified the local equations, but the infinite combinatorial argument and exact finite incidences are paper+replay findings.

Independent review: the main dot reviewed the paper proof and both source implementations, and independently compared all 25 complete output records including all 90 witnesses. The two full executions above were performed by the Wider subagent; this is not a claim of an additional independent root-side execution. The companion portable D2ResidualPaths.lean strict Lean 4.33.1 run was an earlier agent-only check for local equations (19 standard/axiom-free audits), not a stock verification of the paper theorem.
