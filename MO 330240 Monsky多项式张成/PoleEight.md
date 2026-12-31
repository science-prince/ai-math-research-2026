# MO 330240 · Excluding eight highest-order rational poles

**Unfinished exact finite certificate** · Wider / dot+GPT6.2Sol(max) · 2026-12-31.

Together with [the bounds at six](PoleSupport.md) and [seven](PoleSeven.md), there is no nonzero rational annihilator regular at zero with at most eight distinct finite nonzero poles of maximal order. **A nonzero rational kernel, if it exists, has at least nine such poles.** Their order and absolute field degrees are unrestricted. This is not an exclusion of all rational kernels, of arbitrary formal-series kernels, or a solution of the original problem or its selected official leaf. No Lean, stock or official PR is claimed for this supplement.

Official exact target preflight at [dcde3758](https://github.com/lefttosolve2/open-math-agents/tree/dcde3758d1c8c107ebdd1bdf529ea2342ade9225): unchanged parent blob `5e72402ccb382d71b769598a908bf71652ca389c`; no exact proof, next reduction, or matching open PR found.

## Reduction valid at every support size

At each neighbor check the surviving support multiplicity must be 2 or 3, since a weight is never zero. Every support vertex belongs to exactly three checks, and no support pair can occur in two checks. The ternary check incidence masks are binary-linearly independent: otherwise a nonzero sum of these checks would have globally even neighbor incidence, forbidden by [unweighted injectivity](PoleSupport.md).

If a first possible support has size \(m\), fix base cube roots and specialize the weighted graph matrix to a nonzero kernel vector over \(\mathbb F_4\), as in [PoleSeven.md](PoleSeven.md). All \(m\) coordinates stay nonzero by minimality. In the present application \(m=8\) and sizes up to seven have already been excluded. The resulting lift \(a_i\) for each support vertex is nonzero with pairwise distinct cubes. For each ternary check there are the two linear alternatives \(a+\omega b+\omega^2 c=0\) or its conjugate. At each support vertex \(a\), the sum of the other support vertices sharing checks belongs to \(\{0,a\}\) if its number of ternary checks is odd, or to \(\{\omega a,\omega^2 a\}\) otherwise. This is the zero sum of the three lifted cubic roots, and gives two further linear alternatives. All these necessary conditions are field-independent apart from the fixed coefficients in \(\mathbb F_4\).

## Complete incidence and branch certificate for \(m=8\)

If \(p\) pair and \(t\) ternary checks touch the support, then \(2p+3t=24\); \(t\) is even and \(t=0\) would violate unweighted injectivity. There is no other assumed geometric restriction in the following enumeration. The exact result is:
\[
\begin{array}{c|r|r|r|r|r|r}
t & p &\text{ternary-set orbits} &\text{full incidence orbits}&
 \text{labeled full incidences}&\text{linear branches}&\text{survivors}\\\hline
2 & 9 &2&36&847560 &36864&0\\
4 & 6 &5&53&1587600&217088&0\\
6 & 3 &3&6 &134400 &98304&0\\
8 & 0 &1&1 &840    &65536&0\\\hline
  &   &11&96&2570400&417792&0
\end{array}
\]

The [complete reproducible audit](PoleEightAudit.js) implements two ways of obtaining or certifying the full incidence list.

1. Canonical augmentation constructs ternary sets of size \(j\) from all representatives of size \(j-1\), with binary rank and the pair-disjoint condition checked at each insertion. Canonicalization permutes labels in each ternary-degree class. Then each pair graph is constructed by recursively filling the required remaining degree \(3-t_a\) at each vertex, quotienting by the ternary stabilizer.
2. Separately, fix the first ternary check at 012, which is possible conditionally on a nonempty ternary set by relabeling. Direct enumeration of all other checks using explicit binary spans then gives exactly 40, 3,000, 4,680 and 120 labeled ternary sets containing 012 for \(t=2,4,6,8\), respectively. These match the certified, disjoint representative orbits exactly, not just in total count. For each of the 11 fixed representatives, a second pair enumeration starts from every subset of its allowed pairs of the required size and tests its degrees afterwards. This exactly matches the union of the pair orbits under its independently formed ternary stabilizer. Orbit size checks give the full labeled count.

Each linear alternative was checked on every representative. The first algebra route performs elimination in \(\mathbb F_4\) and writes the solution space in free coordinates. The second performs binary rank tests on each row and its \(\omega\)-multiple, testing whether a coordinate form \(e_i\) or a proportionality form \(e_i+\rho e_j\) for some \(\rho\in\mathbb F_4^\times\) belongs to the row space. This is precisely a forced zero coordinate or a forced equal cube, respectively; binary span of each row and its multiple is the same set of forms as quaternary span of the original rows. Both routes reject all \(417{,}792\) branches, so no terminal Vieta test is needed at size eight.

Run `node PoleEightAudit.js` to reproduce; the [actual exact execution log](PoleEightAudit.log) includes every orbit representative and its independent branch counts. The finite enumeration has only been used for support size eight, not to infer any unbounded classification.

Continuation: [PoleMoments.md](PoleMoments.md) gives the stronger lower bound 750 by a uniform integer-moment and Frobenius argument, rather than a larger incidence enumeration.
