# A geometric sieve for complementary-divisor triangles

A strict Lean 4.33.1 certificate for a partial result related to [MO 141744](https://mathoverflow.net/questions/141744) and [Left to Solve](https://lefttosolve.com/p/mo-141744). This is not a proof of nonexistence, a solution of the whole H2, or a claim of official verification, acceptance or priority. No OMA sources, external libraries or network access are required for this local proof.

## Results

* **Shortest edge:** if 0<b≤y≤z are integer lengths and the three face diagonals and body diagonal are all integers, b³⁸>16z²³. The two exact arithmetic cases, including the vanishing residue, are proved. See [Argument.md](Argument.md), §§1–5.
* **Direct H2 application:** any triangle of complementary gaps would require (5/14) X^(8/23) < f < e ≤ d < X−(5/8) X^(23/38), as well as three further inequalities. See [Argument.md](Argument.md), §6.
* **Nonredundancy:** infinitely many tuples (30,525,313^(n+2),377,301,269) pass all of H2's preliminary conditions but violate these new bounds. These tuples are NOT solutions to the triangle equality. See [Families.md](Families.md).

## Source map

All variables below are natural numbers. The following declaration summaries identify the hypotheses explicitly.

- Aspect.lean:478 — Shape32.shortest. Assume 0<b, b≤y, y≤z, b²+y²=U², b²+z²=V², y²+z²=Y² and b²+y²+z²=R². Conclusion 16z²³<b³⁸. No assumption on the gcd.
- Aspect.lean:625,663 — Shape32.Band and Shape32.triangle. Assume 0<f<e≤d<X, d,e,f divide X². Put u=X²/d−d, v=X²/e−e, w=X²/f−f. If 2|u, 2|v and u²+v²=w², all five inequalities of Shape32.Band follow. No prime-power or discriminant condition is assumed.
- Aspect.lean:694–737 — Shape32.H2 is the exact natural-number proposition from the frozen R2 draft in a local namespace; Shape32.bandEquivalence proves H2 ↔ H2Band, not H2Band itself. Its definition text, from “def H2” through “u^2+v^2≠w^2” without adjacent line breaks, hashes to b51cca03793aefcea03ecd21c61ba7df14422a31de68f9fb1624e0bec55317e3. The entire companion R2 draft from which the statement was taken hashes to 91478b8ab8b76f871e96139941921e0626be084b5b6512cb219ca135d118c2c7. No assertion that the draft is on the official main branch is made.
- Families.lean — Pass32.audit and Pass32.separation. The only variable of separation is n : Nat, with no further hypotheses on n. The file imports Aspect, which imports only Init.

## Reproduction

With the matching Lean 4.33.1 utilities on PATH, from this directory:

    sha256sum -c SHA256SUMS
    bash verify.sh

The script compiles both sources with one worker, implicit binders disabled, and warnings treated as errors, then replays each with leanchecker. The saved replay.log records the output from an initially clean directory. The only axioms reported are drawn from propext, Classical.choice and Quot.sound. The proof uses neither native evaluation nor a finite cutoff in the variable n. The local checker is not the OMA official verification pipeline.
