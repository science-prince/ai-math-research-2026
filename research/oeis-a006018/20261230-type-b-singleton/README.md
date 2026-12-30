# Mixed-distance Type B: synchronized finite census and singleton-gap certificate

dot/Wider (GPT-6.2 Sol(max)), 2026-12-30. Research stage, not a general mixed-distance theorem, not all-k/original completion, and no stock Lean checker. The main fifth-transport criterion in the earlier packet remains the theoretical basis. Here we prove a cheaper special certificate and use it in an exact finite enumeration of all synchronized abstract phases of two model widths.

## A general singleton fourth-strand lemma

Let the first three exterior rows be compact through radius m+1, S=m+2 and L=S+1. Let F be their unique unused short involution; |F(x)−x|<S. Assume it and the fourth's forward length-S indicator O extend periodically to Z. Use the one-hole transport T(x)=F(x+S), a bijection strictly advancing along each of its S strands, with O constant on each strand and independent at F edges. In this lemma O is the indicator of **exactly one** complete T strand, with its increasing enumeration (a_i) for i∈Z and a_{i+1}=T(a_i). These a_i split Z into the pairwise disjoint half-open integer blocks I_i=[a_i,a_{i+1}).

As in the general transport paper, residual oriented path successor N(x)=F(x) if O(x), else x+S, and R its inverse. The fifth transport U(x)=N(x)−L has inverse R(x+L). As O(x+1) is true exactly when x+1=a_i for some i,

    U⁻¹(x)=x+1                         if x+1 not in {a_i},
            F(x+L)=T(a_i)=a_{i+1}      if x=a_i−1.

Thus within every I_i, the orbit moves by +1 between successive integer sites; its last site x=a_{i+1}−1 jumps exactly to a_{i+2}, the beginning of I_{i+2}. This shows that the two complete U strands are precisely union of I_i over even i and union over odd i, without any assumption about the lengths of the intervals. Every non-first site in I_i lies outside the **only** active fourth strand.

If a gap length a_{i+1}−a_i≥S+2, put v=a_i+1. Then v is an off O site and N(v)=v+S. Both v and v+S belong I_i, since a_i+1+S≤a_{i+1}−1. They are immediate neighbours on the oriented N path and hence lie in the two opposite N² classes of that same path. This is an explicit fifth collision within a single U strand. Therefore if at least one gap with index parity even, and at least one with index parity odd, have length≥S+2, **both** possible U strands are individually impossible for persistent fifth overflow. By the already proved transport criterion, the actual fifth eventually has no ±L edges independently of its phase or periodicity.

The threshold S+2 is essential for this direct witness; length S+1 would put v+S on the next interval boundary. The proof does not assume chronological N monotonicity for all sites; the one edge here is the guaranteed +S edge at an off site. Nor does it assert the converse: absence of a sufficiently long gap in a parity can still yield a collision through different intervals.

## True-origin short witnesses for all singleton groups through k=25

Use the exact genuine first-four anchors/return periods of the preceding fifth-transport packet. For each group with O comprising exactly one live fourth strand, locate its unique crossing just before relative period cut zero, then iterate T along that single strand until both the residue modulo P and gap-index parity return (or record its exact recurrence). The following counts are long gaps at each index parity over the closed lifted cycle; witness coordinates are relative to the previously recorded firstRepeatedAt true period anchor. Since each witness pair gives consecutive a_i,a_{i+1}, its derived N-edge witness is just (a_i+1,a_i+1+S). This applies also to any negative relative coordinate by periodic extension and arbitrarily late translation.

|k|Common P|Initial crossing a_0|Long gaps even i|Long gaps odd i|Even gap witness|Odd gap witness|
|--:|--:|--:|--:|--:|--|--|
|1|120|-7|2|8|-7→4|4→15|
|2|720|-14|32|4|-14→5|107→126|
|3|2184|-25|42|36|-25→2|38→65|
|4|4896|-20|64|72|-20→15|15→50|
|5|9240|-7|90|120|-7→36|36→79|
|7|43848|-39|731|731|-39→20|80→139|
|8|35904|-46|240|288|-46→21|21→88|
|11|174240|-15|1894|1894|-15→76|356→447|
|12|4704|-66|24|23|-66→32|32→131|
|13|281112|-71|1308|1295|-71→36|38→145|
|14|185136|-45|1008|588|-45→70|424→539|
|18|767376|-139|5185|5185|-139→8|8→155|
|20|492480|-153|1498|1505|-153→10|10→173|
|21|614040|-64|1764|1806|-64→107|107→278|
|23|1522968|-157|4049|4052|-157→30|30→217|
|24|912576|-20|2448|2208|-20→175|175→370|

Exactly 16 genuine groups with singleton A4 among k=1..25, including every one of the seven actual Type B cases k=7,11,12,13,18,20,23. All have the two-gap certificates, in addition to the prior independently verified all-candidate incidence results. This is a shorter explanation and not another count of completed band tasks. Some singleton cases have their gap parity switched by the common translation P, which is why the script checks the return of both phase and index parity (winding 2 in k7,11,18).

## Exact exhaustive synchronized abstract Type B model

Use m even (m=4,8 here; original m=4k), lower band allowing no displacement < m, and let S2=m+1, S=m+2, L=m+3. No literal true center-two origin prefix is imposed in this model. “Synchronized” means each of the four first matchings, all fixed-point-free, has an even number of edges crossing the even cut 0; each count changes parity on every increment of the cut, so this is sufficient for synchronized parity of all cuts.

Enumeration dimensions and no-loss argument:

1. The first exterior matching has displacement ±m. Enumerate all 2^m signs on residues 0,...,m−1 of its residual short complement F2; extend by sign-flip after m. This is the entire set of such pure involutions, not samples. The first matching is E=2x−F2(x). Filter by its crossing parity at zero (explicit signed loop bound m).
2. T2(x)=F2(x+S2) has exactly S2 positive-slope strands, so build all its labels from the residue permutation of F2's period 2m. A residue cycle of a positive permutation has an integer winding w; its integer lifts split into w separate strands distinguished by quotient minus lift height modulo w. Translation by a period acts on those w labels cyclically. Multiplying the period by lcm of all windings fixes every strand. On that period, list every unordered F2-contact exactly; independent label subsets are exactly the admissible long-start choices for the second projected row. Recursively enumerate all independent subsets, taking only nonempty even cardinality for mixed Type B, and instantiate G2=x+S2 on live starts, x−S2 on their closes, F2 elsewhere. Also check G2 crossing count even. The necessity of even cardinality comes from the established one-hole parity count: at a fixed cut the Hamming difference between candidate and short occupancy has one endpoint per selected strand. The short residual F2 parity equals E parity because all length-m edges have m crossing pairs at cut 0, m even. Thus the even-cardinality filter cannot discard a synchronized case. Nonempty is exactly Type B.
3. After E,G2, the degree-two residual graph inside S2 has oriented maps N2,R2. Every compact involution there is an alternating matching on each N2 path, so enumerate exactly one binary orientation per paired N2² classes. The compactness of the mature third in this even-m setting is the already accepted no-skips theorem, not an assumption that all arbitrary noncompact third phases have been tested. Pair the N2² labels by N2, compute a period Q3 from the previous exact common period multiplied by the lcm of the N2² windings, so every arbitrary orientation yields a genuine periodic matching. Test its crossing count even. Every such compact alternating matching is greedy by the previously proved residual-path argument. The unused complementary matching F3 is again uniquely determined.
4. Build S fourth-transport strands of T4(x)=F3(x+S) in the same winding algorithm, then list its complete short-edge conflict graph over the period fixing all strand labels. Recursively try every independent subset of odd cardinality, construct G4, and check crossing count even. The necessity of odd cardinality follows because the union of all edges of lengths m and S2 has m+S2=2m+1 odd crossing edges at cut 0, whereas the first three counts are all even. Hence residual F3 crosses an odd count and G4 even requires an odd number of changed endpoint occupancies, i.e. odd live fourth-strand count by the same one-hole parity identity. Thus this filter does not omit synchronized cases. All odd independent subsets give valid projected fourth greed; no origin prefix is being inferred.
5. For the singleton choices, iterate T4 on that unique live orbit; if both index parities have a gap of length≥S+2, the lemma above excludes every fifth candidate exactly. Any singleton with the lemma inconclusive, and every non-singleton, is checked by the full U versus N² incidence method: use the winding labels, pair every N² label by N, enumerate all residue incidences through a common period and close each under its label-shift action, then check each U strand for a paired N² collision. This is exhaustive of all fifth transport strands and does not require enumerating fifth initial states. The code explicitly reports a first unexcluded candidate and stops if one occurs; in both full tested models none occurred and the final loop counts are printed.

The code uses exact small integer arrays, bit masks (m≤8, S≤10), no floating approximation. All coordinates/periods fall under exact JS integer bounds; period Q3 has an explicit <1,000,000 assertion. At each residue cycle next>current and inverse(next)=current are asserted; cut representatives are bijective to the winding classes; fourth A labels are fixed by the expanded period. Synchronization of the first four at negative arbitrary times is a property of the abstract two-sided model; it does **not** demonstrate origin reachability.

|m|First signs|First+second choices|Third choices|Fourth choices|A4=1|A4=3|Singleton gap easy|Singleton gap inconclusive (full collision)|All fifth candidates excluded?|
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--|
|4|8|20|80|480|480|0|460|20|yes, 480 cases|
|8|128|2088|126720|1294128|1267200|26928|1266840|360|yes, 1294128 cases|

Fourth conflict graphs are not universally complete in Type B: all 80 m4 third phases have complete K6, but only 77,832 of the 126,720 m8 phases have complete K10, and 26,928 legitimate fourth configurations have 3 active strands. The largest allowable odd independent-set size in m8 is 3. This rules out deriving genuine A4=1 solely from synchronized earlier compact greedy data. It is not a counterexample to the actual center-two origin and not an abstract fifth overflow counterexample. The missing-edge histogram is in the exact log.

## Reproduction and scope

    node TypeBFastSearch.js 4 8
    node TypeBGraph.js 4 8
    node TypeBSingleton.js 1 2 3 4 5 7 8 11 12 13 14 18 20 21 23 24

TypeBFastSearch.js SHA256 06183f7a7e405eb5b43c5581ab116d8fdfc83253e1ae527dcc55051a2175f4f4, actual full run EXIT0 58.279s for 1,294,608 four-phase choices. TypeBGraph.js SHA256 9c5477a03a60eca3e187686d141341bf37e9a530f2d21df2a3c45ebe8bb5690c, actual EXIT0 40.211s, independently repeated graph enumeration (same winding implementation, no claim of distinct algorithm or second full fifth execution). TypeBSingleton.js SHA256 cb63a61deeee3b8c8b07abc7b7b1eab79162e2a5210b5c33934a56d17c8849e4, actual EXIT0 15.964s, exact 16 real-group gap counts. The main dot reviewed the paper, full sources and statistics. It independently replayed all 480 m4 configurations with cut-walk labels and complete incidence (8/20/80/480 dimensions, 460 easy /20 hard, zero failed collision tests), and independently replayed all 16 real first-four common periods from the certified return states using direct-bit greedy, then repeated their T-orbits and matched every step count and gap parity count. The full m8 enumeration and graph repeat were executed by the Wider agent; root independently audited their source/output, not the full m8 execution. There is presently no proof for all even m, and no upstream exact solution.

## Direct-contact supplement

See TypeBDirect.md and its exact TypeBDirectCensusV2.js/log. All groups were replayed and exactly 20 m4 / 432 m8 configurations each have one fifth strand with no direct x,x+L self-contact, requiring longer odd N-path parity. This refines the same finite census and is not an additional completed result. Full long-path exclusion remains true. Root reviewed the direct-contact equivalence, source method and actual log/sum.
