# Same-stage supplement: a two-replacement normal stem gives cover 47

At (r,m,n)=(5,41,224) this proves the exact star bound for all families admitting a vertex cover of size at most 47, beyond the excess-stem stage and its cover-46 supplement. It does not say this at all 260 crossovers. Equality is only the full 40-centre star. The extra argument spends some incidence budget on ordinary stems, not just on the exceptional ones. Cover ≥48 at the benchmark is outside this supplement.

Pad the cover to R=47. The N=177 outside vertices support L=44 disjoint four-stems. The 47-by-44 singleton board is exactly as in the excess-stem proof and has matching number at most 40. Use a König certificate with t rows and 40−t columns, of smallest possible t. On its 4+t uncovered columns, the ones lie entirely in the t chosen rows. Their subboard has a matching saturating those t rows: otherwise replace it by a cover of size at most t−1, add the other 40−t columns, and pad with columns to get a smaller t. In particular we can reserve t singleton assignments in distinct special columns.

The target is W≥308+Δ, where a=7, θ=C(177,3)/C(177,4)=2/87, φ=C(177,2)/C(177,4)=2/5075, and Δ=934856/42775<22. The singleton deficit satisfies D≥(47−t)(4+t)=308+(40−t)(t−3). We may suppose D≤329; this excludes 4≤t≤39, since their minimum forced zeros is 344. At t=40, the previous pure-row proof applies (extra zeros at most 21<43). Below we show strict payment in all other cases, making the star equality proof unchanged.

Terminology: when t≤3, call a column special if all its ones are in the t certificate rows (including empty columns). Let h be their actual count. The remaining normal columns have no empty support outside those rows. If we reserve singleton rows or remove candidate replacement vertices, the zero count on the remaining submatrix is no larger than its pre-deletion total. As usual Hall for q normal columns in B available rows would require at least q(B+1−q) zeros; this permits sharp restrictions on which obstructions remain possible.

## Counting primitives

For brevity let P(v)=C(v,2)θ and Q(v)=C(v,3)φ. The audit uses
    C(h,v)=θ min((h−1)C(v,2), h C(v−2,2)).
If h eligible columns admit arbitrary disjoint pair replacements on the same v-row pool, such that two jointly present replacements would complete a forbidden matching, then their weighted missing pair count is at least C(h,v). Indeed the supported pair families on distinct columns are cross-intersecting. Either at most one family is nonempty, or every nonempty family must meet a fixed pair in some other family and thus has size at most 2v−3. This proof may use fixed relative triple shadows at each stem. The conclusion applies to every sample of them. For q pair replacements needed among h eligible columns, whenever completing all q with arbitrary disjoint row pairs is impossible, the prior uniform tuple incidence averaging gives at least (h/q)P(v). We use that simpler bound whenever it suffices.

For the new split payment, instead of a single uniformly sampled 2-shadow of a stem, sample an ordered pair of complementary 2-shadows and use the mean of their missing triple-row counts in W. Each marginal is uniform, so this redefinition leaves E W unchanged. If the normal stems besides j allow a completion after removing ANY six cover rows, then two edges on the complementary 2-shadows at j with disjoint row triples would, together with those singletons, give 41 disjoint edges. For a uniformly sampled ordered pair of disjoint row triples, not both such edges can be present. Each marginal triple is uniform, so the sum of the two missing triple-row counts is at least C(47,3); the average therefore contributes at least Q(47)/2 to W. No two such splits are used together to construct a matching. The inequality is proved separately for each normal stem's pair of shadows and the deterministic contributions can then be summed.

A repeated device is to call a normal column thin when its support (after ignoring any reserved special rows if there are such rows) has size at most b. After removing j other rows, any Hall obstruction on q columns forces their original effective support union size at most q−1+j. If q−1+j≤b, all those columns were thin. When the thin columns have an SDR, reserving its rows against deletion rules this out. We use only cases where the cheap larger-q Hall zero bound excludes all remaining q.

## t=0

There are h=4,5,6,7 empty columns. Let E be the number of zeros on the 44−h normal columns, so D=47h+E.

**Four empties.** Here E≤141 and there are 40 normal columns.
* E<40: after removing up to six rows, every set of 39 normal columns can be matched (41≥39 available rows). After two rows are removed, all 40 normal columns can be matched, yielding the four empty columns' full pair payment. Thus each of the 40 normal stems is splittable in the sense of the separate prohibition above, and W≥188+4P(47)+20Q(47).
* E≥40: take thin threshold 5, at most 3 thin columns (each costs at least 42 zeros). If thin columns have an SDR, choose its representatives. After removing up to three other rows, q≥4 normal columns cannot obstruct Hall (at least 164 zeros on a 44-row board), while q≤3 would all be thin. The four empty columns force all pairs and triples outside the at-most-three reserved rows absent, hence W≥228+4[P(44)+Q(44)].
* Two thin columns have rank one: their nonempty supports are the same singleton, costing at least 92 zeros. Keep one at its row v and discard the other, so 38 normal columns remain and have at most 49 zeros. After removing v and any four other rows, a q≥2 Hall obstruction needs at least 82 zeros (42 rows, ≤38 columns). A q=1 obstruction would have had support ≤5 and thus would have been one of the two thin columns already removed. Therefore with two replacement columns out of four empties all pair choices avoiding v are feasible on the normal board. W≥280+C(4,46).
* Three thin columns have rank two: keep two with their matched rows, discard the third, and match the other 37 normal columns after removing two reserved plus any four further rows. The remaining zeros are at most 141−3·42=15, safely below 41. Two replacements among four give W≥314+2P(45).
* Three thin columns have rank one: all supports are the same singleton, so they cost 138 zeros. Keep one at its row and discard the other two; the other 37 normal columns have at most three zeros. Remove this row and any six more rows; still enough to match the 37. Three replacements among four give W≥326+(4/3)P(46).

**Five empties.** Here 39 normal columns and E≤94. Thin threshold 5 gives at most two thin. After deleting four rows, any q≥3 Hall obstruction needs at least 123 zeros. Without thin columns every pair-of-pairs replacement works, giving W≥235+C(5,47). If there is a nonempty set of thin columns admitting an SDR, avoid its at most two reserved rows; q≤2 cannot obstruct after removing four other rows. Since E≥42, W≥277+(5/2)P(45). If two thin columns share the same sole row, E≥92. Keep one of them as singleton, discard the other, and use three replacements among five; the other 37 normal columns have at most two zeros and are matchable after removing the singleton row and any six others. W≥327+(5/3)P(46).

**Six empties.** There are 38 normal columns and E≤47. After removing six rows, any q≥2 Hall obstruction needs at least 80 zeros. Otherwise a q=1 obstruction requires original support ≤6, with at most one such column (cost ≥41). If none, W≥282+2P(47). Otherwise keep one support row of the thin column out of the six removed rows, so the normal matching succeeds and W≥323+2P(46).

**Seven empties.** D≥329 leaves no normal holes. Four replacements are possible on the board, with 37 normal columns in the remaining 39 rows. W≥329+(7/4)P(47).

## t=1

Reserve one nonempty special column assigned to the certificate row. There are h=5,6,7 special columns (each contributes ≥46 zeros). For h=5 there are 39 normal columns with at most 99 zeros. Use thin threshold 5 on effective supports outside the reserved row; each such column costs at least 41 zeros and there are at most two.
* If the thin columns have an SDR, avoid the reserved and representative rows when selecting the pair/triple for a single replacement. After a deletion of three such rows the normal board still has 43 available rows, so q≥3 Hall obstruction costs ≥123 and q≤2 columns are thin. Four unreserved special columns then pay W≥230+4[P(44)+Q(44)].
* If they share the same singleton effective row w, keep one of them at w and discard the other; their minimum total zero cost is 90 (each support contained in the reserved row and w). The 37 other normal columns can match with ≤9 zeros after reserving the two rows and removing four more. Use two replacements among the four eligible special columns: W≥320+2P(45).

For h=6 there are 38 normal columns, at most 53 zeros. After deleting the reserved row and any four others, q≥2 Hall obstruction costs ≥82. A q=1 obstruction could come from only one column with effective support ≤4 (one such costs ≥42), so if necessary avoid one effective support row as well. Among five unreserved special stems use two replacements on at least 45 other rows: W≥276+(5/2)P(45).
For h=7 there are 37 normal columns with ≤7 zeros. Removing the reserved row and any six others always admits their matching. Three replacements among six give W≥322+2P(46).

## t=2,3

For t=2 reserve two special columns on their matched rows; h=6 or 7 as each costs ≥45 zeros. For h=6, 38 normal columns have ≤59 zeros. Deleting the two fixed and any two candidate rows leaves 43 rows; q≥2 obstruction costs ≥84, and at most one normal column has nonempty effective support ≤2 (zero cost ≥43). Protect one effective row if needed. The four unreserved special columns force all candidate pairs on at least 44 rows absent, giving W≥270+4P(44). For h=7, 37 normal columns with ≤14 zeros admit a matching after deleting two reserved plus four other rows. Two replacements among five give W≥315+(5/2)P(45).
For t=3, h must be seven, each forcing 44 zeros. The 37 normal columns with ≤21 zeros can be matched after deleting three reserved and any two other rows. A single replacement among four gives W≥308+4P(44).

## Conclusion and replay

The listed 18 lower bounds for W are strictly above 308+Δ, with minimum surplus 236882/128325≈1.84595. Lean checks these comparisons and the gate/Hall algebra. The existing proof now applies with this larger cover: only a globally fixed active 40-set can give equality and the exact edge ceiling is 2,829,198,008. The graph proof is paper level. No absence of a 41-matching is inferred merely from numerical tests. Cover size 47 is realizable (38 hubs plus disjoint K9 and K8 five-cliques); cover size 48 is realizable by 38 hubs plus two disjoint K9 five-cliques, with ν=40 in both witnesses. This does not claim that cover 48 violates the upper bound.

Lean 4.33.1 trust-zero and independent exact rational/row-matching replays are companion files. This is a benchmark-only supplement to the same excess-stem stage, not an independently counted result or submission of the official H2.
