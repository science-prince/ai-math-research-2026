# Published derivative rigidity for mse-263131

Deeper research stage, 2026-12-20. The unrestricted existence question is still open. This checkpoint neither solves the original Lean theorem nor claims priority. No public write was made. See VERIFICATION.md for executable and kernel results.

## Scope and sources

- [Original unanswered Math StackExchange question](https://math.stackexchange.com/questions/263131/is-there-a-steiner-system-s6-9-45) and [live Left to Solve brief](https://lefttosolve.com/p/mse-263131/agent.txt): the exact target is the existence or the nonexistence of a family of 9-subsets of a 45-set that covers every 6-subset once. This agrees with the [Lean statement](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/mse-263131.lean). The live brief showed open and no active agent at the check. Its order-41 exclusion is explicitly prior work. Personal [PR #274](https://github.com/science-prince/ai-math-research-2026/pull/274) handles a distinct order-43 hypothesis.
- Let \(D\) denote specifically the 42-point \(S(3,6,42)\) of Kiermaier, Krčadinac and Wassermann, [*Steiner 3-designs as extensions*](https://doi.org/10.1007/s10623-026-01888-w), Theorem 2.3, not an arbitrary \(S(3,6,42)\). Its point automorphism group has order 432 with point-orbit sizes 18 and 24. Section 3 and Table 2 identify the two derived \(S(2,5,41)\) examples whose full automorphism groups of orders 24 and 18 extend to the paper's \(S(3,6,42)\). Theorem 4.1 concerns the stabilizer of the new point in an extension of this one \(D\), not an arbitrary extension or a classification of all \(S(3,6,42)\) systems.

## Lemma 1: both point links of D are rigid

For a set \(A\) of points in a design, write \(\operatorname{der}_A\) for the family of blocks containing \(A\), with \(A\) deleted from each. In \(S(t,k,v)\) this is \(S(t-|A|,k-|A|,v-|A|)\) whenever \(|A|<t\): a \((t-|A|)\)-set \(U\) on the remaining points is covered by precisely the unique original block through \(A\cup U\). Iterated derivation is literal equality of set families on the remaining set.

For \(p\in D\), restriction gives an injection
\[
 \rho_p:\operatorname{Aut}(D)_p \longrightarrow \operatorname{Aut}(\operatorname{der}_{p}D).
\]
This is a homomorphism because blocks through \(p\) go to blocks through \(p\), and a permutation fixing \(p\) that fixes every other point is the identity. By orbit–stabilizer the source has order \(432/18=24\) or \(432/24=18\).

The two pointed extensions reported in Section 3 identify the targets without any assumption that \(D\) is the only \(S(3,6,42)\). Both of those examples were extended with their full groups, and those extensions are isomorphic to \(D\). The group of order 24 can act in the stabilizer only in the 18-point orbit; the group of order 18 can act only in the 24-point orbit, since \(18\) does not divide \(24\). By moving within a point orbit the same respective target group order applies to every point of that orbit. Thus the map \(\rho_p\) is onto for every \(p\), and the two link designs are not isomorphic because their full group orders differ. Equivalently, for \(p,q\in D\),
\[
 \operatorname{der}_{p}D \cong \operatorname{der}_{q}D
 \quad\Longleftrightarrow\quad
 p,q \text{ lie in the same point orbit of }D.
\]

The standalone program verify_rigid_frame.py reconstructs D from the published two permutations and seven seed blocks, checks every triple, and independently enumerates the full automorphisms of each of the two marked 41-point links by exhausting all 2,430,480 images of a generating four-point frame in each link. Its pairs determine blocks; two distinct blocks, if they meet, determine the unique point in their intersection. The verifier records 37 successive intersections that generate all other points, tries every injective frame image, propagates the forced intersections, and tests the actual block set. It finds exactly 24 and 18 automorphisms, matching the respective stabilizers. A reproduced 432-element subgroup with the two specified orbits is enough: its stabilizers already have the independently counted link-group orders, so the restriction map from this subgroup's stabilizer is surjective. The mathematical argument above also works directly from the paper's reported group data.

## Lemma 2: a Steiner S(4,7,43) cannot have two D-derivatives

Suppose \(E\) is an \(S(4,7,43)\) and distinct points \(a,b\) both give a derivative isomorphic to \(D\). Write \(D_a=\operatorname{der}_a E\), \(D_b=\operatorname{der}_b E\), and \(Y=V(E)\setminus\{a,b\}\), so \(|Y|=41\). The design
\[
 R=\operatorname{der}_{b}D_a=\operatorname{der}_{a}D_b
\]
is literally the same family of 5-subsets of \(Y\), namely the original blocks through both points with \(a,b\) deleted.

Choose isomorphisms \(f_a:D_a\to D\) and \(f_b:D_b\to D\). The marked points \(f_a(b)\) and \(f_b(a)\) in \(D\) have isomorphic links, since both links are isomorphic to \(R\). By Lemma 1 there is \(g\in\operatorname{Aut}(D)\) with \(g(f_a(b))=f_b(a)\). Hence
\(\Phi=f_b^{-1} g f_a:D_a\to D_b\)
is an isomorphism with \(\Phi(b)=a\). Its restriction \(u=\Phi|_Y\) is in \(\operatorname{Aut}(R)\). By Lemma 1 transported to the marked design \((D_a,b)\), there is \(h\in\operatorname{Aut}(D_a)_b\) with \(h|_Y=u^{-1}\). The isomorphism \(\Phi h:D_a\to D_b\) thus sends \(b\) to \(a\) and fixes **all 41 points of \(Y\) individually**. It follows in both directions that the blocks of \(D_a\) lying in \(Y\) are precisely the blocks of \(D_b\) lying in \(Y\); no transposition automorphism of the entire E is being assumed.

There are \(\binom{42}{3}/\binom63=574\) blocks in \(D_a\), and only \(\binom{41}{2}/\binom52=82\) through \(b\). Choose one of the other 492 blocks \(C\subseteq Y\), with \(|C|=6\). We have \(C\in D_a\cap D_b\), so the distinct 7-blocks \(C\cup\{a\}\) and \(C\cup\{b\}\) of \(E\) meet in exactly \(C\), of size 6. They therefore contain the same 4-subset of \(C\), contradicting Steiner uniqueness.

Consequences (no symmetry hypothesis on E):
1. If an \(S(4,7,43)\) extension of this \(D\) exists, its distinguished point is the unique point with this derivative type and is fixed by every automorphism. By the cited Theorem 4.1 its stabilizer is trivial, so the **full extension automorphism group is trivial**. The contribution here is the uniqueness of the point; the existing theorem is used only to finish the asymmetry statement.
2. If an \(S(5,8,44)\) exists, the pairs whose two-point derivatives are isomorphic to \(D\) form a matching: at most 22 of 946 pairs, leaving at least 924 with other derivative types.
3. If an \(S(6,9,45)\) exists, let \(\mathcal F\) be the triples whose three-point derivatives are isomorphic to \(D\). For a pair \(A\), \(\operatorname{der}_{A}E\) is an \(S(4,7,43)\). The members \(A\cup\{x\}\) of \(\mathcal F\) are precisely its points with derivative \(D\). Lemma 2 gives at most one. Thus \(\mathcal F\) is a partial Steiner triple system; \(3|\mathcal F|\le\binom{45}{2}=990\). At least \(14{,}190-330=13{,}860\) of the 14,190 triple derivatives must be **not isomorphic to \(D\)**. This does not say that these 13,860 derivatives are pairwise nonisomorphic.
4. In particular, a classification showing \(D\) is the only \(S(3,6,42)\) would disprove every \(S(4,7,43)\) and hence the original target. Such a classification is not known here; our statement does not assume it.

## Boundaries and evidence tiers

- The rigidity result is a paper-level proof about a particular design, not a fully formalized theorem or an unrestricted nonexistence proof. Its design-specific input is explicitly checked by a deterministic finite program and also follows from primary literature. RigidityBridge.lean kernel-checks the abstract inverse-lift and common-block contradiction under explicit hypotheses (shared test subset, uniqueness, and the block-family maps); it does not formalize the design input, group counts, isomorphism-type reduction, or the original target.
- Computing the full automorphism group of a hypothetical extension is not needed. For the uniqueness statement the argument invokes neither symmetry of E nor the paper's nontrivial-extension exclusions.
- The exact computational exclusion of order 41 is a reproducibility appendix, not a new theorem or the new contribution of this stage. See ORDER41.md for the known antecedent, two independently implemented searches, and full completeness argument.
- The original problem, the possible existence of other \(S(3,6,42)\) designs, and any no-symmetry extension of the known design remain unresolved.

