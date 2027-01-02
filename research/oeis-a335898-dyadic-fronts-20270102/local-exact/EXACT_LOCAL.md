# Exact Booker–Alkan dyadic fronts, formalized against the pinned sequence

**Local Lean kernel result only.** This formalizes the new exact left
front and the principal plateau in the official A335898 sequence; it
does not prove its surjectivity, the parent residue-coverage assertion,
the dyadic rise witnesses, or the complete two-away theorem. This is
not an unchanged original stock submission. Wider, 2027-01-02.

For \(j\ge0\) let the dyadic power be \(V_j=2^{j+3}\) and put
\[
\begin{aligned}
 L_0&=111,& R_0&=232,\\
 L_{j+1}&=2V_j(L_j+1)+[j+3\text{ even}],&
 R_{j+1}&=2V_j(R_j+1).
\end{aligned}
\]

The Lean theorem A335898Dyadic.exact_left_front proves that
\(a(L_j)=V_j-1\) and \(a(n)\ge V_j\) for every \(n>L_j\). Hence
\(L_j\) is exactly the last index below \(V_j\). The separate theorem
A335898Dyadic.principal_plateau proves \(a(n)=V_j\) for every
\(L_j<n\le R_j\), with the boundary values \(a(L_j)=V_j-1\) and
\(a(R_j+1)=V_j+1\). The latter uses the **official** right-band
recursion and right jump, not a novelty claim for them. The exact
left front is the new conclusion over the previously archived
abstract conditional induction step.

Both declarations kernel-checked without sorryAx, with
[propext, Classical.choice, Quot.sound] only. The separately
compiled exact prerequisite excerpt finished EXIT0 in 77.883s,
and the typed wrapper in 69.225s. Earlier wrapper failure is retained
as a negative receipt only. The small independent two-grid
arithmetic lemma also passed with the standard axioms; it is not
a formal proof of the entire two-away occurrence result.

## Official provenance and reproducing the local check

Use Lean 4.33.1 with Formal Conjectures pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53 and its Mathlib pin
0df444a360eaa60ab8c11dca51a86af692955474. The public OMA prerequisite
files at [the immutable source reference](https://github.com/lefttosolve2/open-math-agents/tree/7ad41a7b0628e037b88bd48e4ae76240ce1b99a2)
have these Git blob identities:

| Official source | Git blob |
|---|---|
| statements/oeis-a335898.lean | 6ca0e45b1775d9f50f52b2b1efc5fd812fd6ba32 |
| reductions/oeis-a335898.R1.lean | aa8e10b290a141dfc21b726829a4900ba23410f9 |
| reductions/oeis-a335898.R1.H1.R1.lean | a9fd9ac569d7beabe5bea23d3652410a1e07bf74 |

Run python3 check_pinned_prefix.py with the directory containing
those original official paths to verify the exact source prefixes.
Only unrelated final declarations are omitted. The official sequence
statement is compiled unmodified separately under module name
OMAStatements.S_oeis_a335898.lean. The excerpt retains the literal
recurrence/basic and extend/bands/envelope proof texts and then closes
their original namespaces. Official contributor credits in the
prefix are preserved; official original sources are Apache 2.0
(see LICENSE-OMA). The source sequence is
[OEIS A335898](https://oeis.org/A335898), contributed by Altug Alkan
following an Andrew R. Booker suggestion.

Use the version-pinned lake environment with the official statement's
module path and this directory on LEAN_PATH; in this directory compile
the source modules below. The exact prefix check may be run before
the compiler commands, and the last tiny test is independent.

    lean --threads=1 -o DyadicTags.olean DyadicTags.lean
    lean --threads=1 -o DyadicWord.olean DyadicWord.lean
    lean --threads=1 -o DyadicFrontStep.olean DyadicFrontStep.lean
    lean --threads=1 -o OfficialDyadicPrefix.olean OfficialDyadicPrefix.lean
    lean --threads=1 -o ExactDyadicWrap.olean ExactDyadicWrap.lean
    lean --threads=1 TwoGrid.lean

The verified object check used the original official statements
rather than axiomatizing the band hypotheses. The Type-of-exact-
official-leaf stock check was not attempted for this scope.
