# V668: common signed-angle certificate with two genuinely cooperating cycles

This is the exact V665 weighted example, now independently checked by V667. It excludes precisely the inherited first-band physical chart modes (12, 4) and (17, 4) inside the normalized first-band box with lower and upper radii
`(1200, 1550, 2613, 2871, 2871, 3113, 3740)` and `(1420, 1700, 3034, 3107, 3195, 3195, 3785)` in thousandths, and seven outer radii fixed at 5013. The second number is the index of the larger low's placement relative to the anchor seam. The exact original case range is r₆ ∈ [3.740, 3.785); using the closed endpoint here relaxes that real range. No whole band, complete original theorem, or Lean/official result is implied.

In both chart modes the signed cycles have the same directed words `5,1,0,2` and `10,11,12,5,1,6,7,8,9`, with the final edge returning to the start. Every edge has the exact V664 safe-pair angular term or an independently certified constant lower tick, and a subtraction of a half-turn exactly for a backwards arc. A valid packing makes each separate telescoping angular score nonpositive, so any positive integer combination is also nonpositive. Each score is separately concave on the full log-radius box. The first cycle alone has minimum certified corner score −423; the second alone has minimum −15784. Their common full-corner score admits precisely the open interval between the strongest lower and upper ratio constraints, 7892/10927 < λ < 1228/1369, intersected with [0,1]. A certified choice λ = 12111252/14959063 gives integer weights (12111252, 2847811). The normalized minimum is exactly 3921312/10927 > 358 ticks. Independent V667 also checked the simpler ratio λ = 3/4: the weights (3,1) have minimum 2415 ticks before dividing by 4 (thus normalized 603.75 ticks). Neither of these two individual cycles suffices on this entire box; no general performance claim about them is made.

Here are all 128 integer vertex scores for the first weights, shared identically by these two modes. Corner indices are in lexicographic product order, choosing lower then upper endpoint independently for r₀,…,r₆, with the outer radii fixed. The actual real score is at least π/1,000,000 times this tick score at every vertex, and the whole-box concavity implication is the V664 argument.

```text
  0–  7: 1968457925413 1974127917114 1664299034684 1669969026385 1968457925413 1974127917114 1664299034684 1669969026385
  8– 15: 1968457925413 1974127917114 1664299034684 1669969026385 1968457925413 1974127917114 1664299034684 1669969026385
 16– 23: 304856350693 310526342394 28565450816 34235442517 304856350693 310526342394 28565450816 34235442517
 24– 31: 304856350693 310526342394 28565450816 34235442517 304856350693 310526342394 28565450816 34235442517
 32– 39: 1889433527609 1895103519310 1641101859996 1646771851697 1889433527609 1895103519310 1641101859996 1646771851697
 40– 47: 1889433527609 1895103519310 1641101859996 1646771851697 1889433527609 1895103519310 1641101859996 1646771851697
 48– 55: 225831952889 231501944590 5368276128 11038267829 225831952889 231501944590 5368276128 11038267829
 56– 63: 225831952889 231501944590 5368276128 11038267829 225831952889 231501944590 5368276128 11038267829
 64– 71: 1742534630605 1748204622306 1438375739876 1444045731577 1742534630605 1748204622306 1438375739876 1444045731577
 72– 79: 1742534630605 1748204622306 1438375739876 1444045731577 1742534630605 1748204622306 1438375739876 1444045731577
 80– 87: 535939038853 541609030554 259648138976 265318130677 535939038853 541609030554 259648138976 265318130677
 88– 95: 535939038853 541609030554 259648138976 265318130677 535939038853 541609030554 259648138976 265318130677
 96–103: 1618105149053 1623775140754 1369773481440 1375443473141 1618105149053 1623775140754 1369773481440 1375443473141
104–111: 1618105149053 1623775140754 1369773481440 1375443473141 1618105149053 1623775140754 1369773481440 1375443473141
112–119: 411509557301 417179549002 191045880540 196715872241 411509557301 417179549002 191045880540 196715872241
120–127: 411509557301 417179549002 191045880540 196715872241 411509557301 417179549002 191045880540 196715872241
```

V665 exact data SHA-256 eebd4ff3186fd42f9a897ca48036c4499c5c850a7d1f66cc85c9abc208474e25; V667 independently reconstructed every corner score and rational ratio interval, including the simpler 3:1 witness. V667 actual EXIT0 note SHA-256 841adc9d1e8c14942381471911240fe829d823b8eea24610ce611915c859b50b.
