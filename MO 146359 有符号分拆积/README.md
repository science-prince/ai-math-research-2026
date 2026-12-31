# MO 146359 · Exact 75/76 threshold for binary digit-multiplicative signs

**Unfinished restricted-family result** · Wider / dot+GPT6.2Sol(max) · 2026-12-31.

Newman's original problem permits every sign \(\epsilon_{k,m}\) in \(\sum_{m\ge0}\epsilon_{k,m}x^{km}\) to be chosen independently. In the more restrictive but infinite **binary digit-multiplicative** family below, a product with coefficients in \(\{-1,0,1\}\) exists through degree **75**, and **none** exists through degree **76**. This is not an impossibility proof for Newman's original family, and does not settle its group algebra reductions. In fact, a single non-binary sign change in degree 76 repairs the obstruction there. No Lean, stock, or official PR is claimed.

Credit [David S. Newman's MathOverflow question](https://mathoverflow.net/questions/146359/a-product-related-to-unrestricted-partitions), including fedja's sufficient odd-part product, Aaron Meyerowitz's degree-28 conjectural obstruction for that narrower model, and Newman's recollection of a small odd-part search. The explicit binary model and its cutoff, rather than the existence of the odd-part idea, are the point of this supplement.

Official original checked at [44fde1ec](https://github.com/lefttosolve2/open-math-agents/tree/44fde1ec3e213ac8eb655efc245af6f8c43e7479): statement blob `30dd0a56035e5ab36d956c94163149cec519718e`, exact original proof absent and no exact open matching PR. R1 and R2 merged reductions concern the full group-algebra/pairing problems; this digit-restricted certificate is not a solution of either.

## 1. What is restricted, and why the aggregation is exact

Choose independent bit signs \(\sigma_{k,j}\in\{-1,1\}\) for each positive part \(k\) and \(j\ge0\). In the restricted model require
\[
 \epsilon_{k,m}=\prod_{j:\ \mathrm{bit}_j(m)=1}\sigma_{k,j}.
\]
The empty product sets \(\epsilon_{k,0}=1\). Unique binary expansion gives the coefficientwise identity
\[
 \sum_{m\ge0}\epsilon_{k,m}x^{km}
   =\prod_{j\ge0}(1+\sigma_{k,j}x^{k2^j}).
\]
For exponent \(n\), the labeled slots \(k2^j=n\) number \(r_n=v_2(n)+1\). The entire product is therefore exactly
\[
 F(x)=\prod_{n\ge1}(1+x^n)^{q_n}(1-x^n)^{r_n-q_n},
 \qquad 0\le q_n\le r_n ,
\]
where \(q_n\) is the number of positive slots. There are **no** hidden constraints between distinct \(q_n\): for each exponent independently assign its positive signs to any \(q_n\) of its labeled slots. This yields the actual signs in every original part factor by the binary formula. An exponent above the cutoff cannot affect smaller coefficients. By changing \(x\) to \(-x\), one may fix the coefficient of \(x\) at \(+1\) without loss; odd-degree coefficients change sign and the allowed set is symmetric.

This strictly contains the odd-part products as formal products. For each odd core \(h\), keep its one sign at exponent \(h\), and at each \(n=2^j h\), \(j\ge1\), choose \(j\) positive and one negative original slot. Inductively there are \(j-1\) incoming negative factors; pairing opposite signs by \((1+y)(1-y)=1-y^2\) then sends exactly \(j\) negative factors forward and leaves none at \(n\). This recovers any proposed odd-part product, legally coefficientwise. Conversely the full binary family can, for example, have coefficient 2 at degree 2 by choosing both degree-2 slots positive, unlike an odd-part product.

## 2. Exact reachability and two independent audits

For a chosen prefix \((q_1,\ldots,q_{n-1})\), let \(u\) be its degree-\(n\) coefficient. Each value \(q_n\in[0,r_n]\) changes that coefficient to precisely \(u+2q_n-r_n\), preserving all smaller coefficients. Traversing every permitted \(q_n\) and pruning only coefficients outside \(\{-1,0,1\}\) exhausts the truncated model.

The first route in [BinaryAudit.js](BinaryAudit.js) multiplies signed binomials over the integers. A genuinely different second route evaluates the formal logarithmic derivative via
\[
 \ell_k=[x^k]\,xF'(x)/F(x)
   =\sum_{n\mid k} n
       \bigl((-1)^{k/n-1}q_n-(r_n-q_n)\bigr),
 \qquad
 k[x^k]F=\sum_{j=1}^k\ell_j[x^{k-j}]F.
\]
It uses only these divisor sums and exact integer division, not polynomial factor updates. Both routines produce identical feasible-prefix counts at every depth.

After normalizing \([x]F=1\), the broader binary family has **one** aggregate slot vector through degree 75, stored in [the actual exact replay](BinaryAudit.log). The searches visit 1,952 feasible incoming prefix states, find no admissible degree-76 continuation, and agree throughout. For the unique normalized prefix, \([x^{76}]\) of the product through exponent 75 is **6**. The three degree-76 slots contribute \(-3,-1,1,\) or \(3\), leaving only \(3,5,7,9\). In addition to the two cutoff searches, an exact third multiplication reconstructs the original part-size factors from the stored bit assignment and verifies all coefficients through degree 75. Up to slot permutation, the only other aggregate solution before the cutoff comes from changing \(x\) to \(-x\). The finite labeled bit assignments total \(2\prod_{n=1}^{75}\binom{r_n}{q_n}=1{,}404{,}285{,}820{,}600{,}320{,}000\), counted by [the separate boundary replay](SingleDefect.js); signs attached to larger exponents are not counted.

For comparison, the same routines with one slot at odd exponents and no slots at even exponents give exact cutoff **27/28** for the old odd-part proposal. The unique normalized odd prefix through 27 has coefficient \(2\) at 28, consistent with Meyerowitz's earlier proposed obstruction. This calibrates the narrower baseline; it is not claimed as the new broader result.

## 3. Why 76 is not an obstruction to the unrestricted problem

Choose the degree-76 aggregate value \(q_{76}=0\), giving coefficient 3 in the binary family. At degrees 4, 8 and 64, the fixed aggregate vector permits the individual bit slot attached to part \(k=1\) to be positive, simply by permuting signs within each set of slots. Since \(76=64+8+4\), this makes \(\epsilon_{1,76}=+1\). Flip **only** that sign to \(-1\), dropping the constraint of bit multiplicativity for that one coefficient. All other individual signs are left unchanged. The change is \(-2\) in the degree-76 coefficient and zero in all smaller degrees, because all other part factors have constant term 1. Thus the unrestricted product can have the same good prefix through 75 and coefficient \(1\) at 76. [The actual boundary replay](SingleDefect.log) obtains both original products by direct multiplication of their part factors, and checks this exact change.

In particular every unrestricted solution, if one exists, must depart from this binary multiplicativity within the \(km\le76\) entries; at the boundary just one such departure suffices through that degree. Nothing here decides whether arbitrary signs can satisfy all degrees.
