# Solvable normal quotient transport and a two-child reduction

**Status:** The known Hall solvable-case archive is extended to a proof of solvable-normal quotient transport. The formal Frobenius target on Open Math Agents is not solved by this archive. The underlying mathematical Frobenius theorem is known by Iiyori–Yamaki; what remains here is the standalone Lean formalization of the radical-free case. This is a personal draft, not an official submission or merge.

## Exact split of the nonnilpotent Lean target

The candidate `opg-subgroup-formed-by-elements-of-order-dividing-n.R3.H2.R2` refines the current R3.H2 hypothesis using two nontrivial children:

- **H1 (solvable-normal transport).** Let G be finite and N solvable normal. If the Frobenius equality condition always yields a subgroup of the requisite order in G/N, it does so in G.
- **H2 (radical-free group case, unresolved here).** For nontrivial finite G with no nontrivial solvable normal subgroup, every positive n dividing |G| for which exactly n elements satisfy x^n=1 is the cardinality of a subgroup.

The reduction is strong induction on |G|. The trivial group is handled directly. If G has a nontrivial solvable normal N, then G/N is strictly smaller, the induction hypothesis applies to it, and H1 lifts the result. Otherwise apply H2. In particular any least-cardinality formal counterexample can be restricted to the radical-free regime.

## Kernel-checked transport proof

Given a nontrivial solvable normal N, take its last nontrivial derived subgroup and then its p-torsion for a prime divisor p of its order. This gives a nontrivial characteristic elementary-abelian subgroup D of N; its image A is normal in G. In G/A, the normal image N/A is solvable and strictly smaller than N. The third isomorphism theorem identifies the quotient by that normal image with G/N. Induct on |N| and then lift from G/A through A using the elementary quotient lemma in the previous stage. The p-dividing-n branch saturates counting inequalities; the coprime branch uses root lifting and Schur–Zassenhaus, as detailed in the earlier README.

The exact typed local `FrobeniusSolvableNormal.of_solvable_normal` takes the classical lower count as an explicit hypothesis, not an axiom. The receipt is EXIT0 and lists only `propext, Classical.choice, Quot.sound`. In the stock H1 candidate the lower theorem is discharged by @ordinarybob's accepted upstream Frobenius root-count proof via Speyer's Burnside method, exact original Git blob `bd900c8fb20363d0126ba2123d7ee55ce95ed0a5`; its standalone exported signature is adapted without changing its counting proof.

## Original stock receipts and exact input pins

The original local checker is unchanged, Git blob `d399e72ec239fd59ca92b7bc720d42580d471c12`. Upstream main pin used: `b97c09391903b84fa04a8947d240d919c7345273`. Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1. The archived exact reduction has Git blob `67c8e8622240d26fa2961331817c0a98a1f7aa74` and SHA-256 `7c390e46da7e6268fe012c9cb34fa073fdf4ca0033cc42a7adce6c8b00e087cb`. Original stock accepted it: EXIT0, guard ok, only the three standard axioms; 33.82 seconds total, 7.66 seconds in Lean. The source and raw verdict JSON are included.

The candidate H1 must be evaluated with the exact R2 parent staged locally; that parent is **not asserted to be merged or accepted on the official site**. Candidate v1 was genuinely rejected by the original checker: broad Mathlib interpreted the glued token in `0<m` as the Matroid `<m` relation. v2 changes only that whitespace. The v1 raw logs are preserved; they are not success evidence. **V2 passed the unchanged checker**: EXIT0, OMA guard ok, only the three standard axioms, 57.99 seconds total and 44.75 seconds Lean. Exact source Git blob `09e6d68eb3ce9ef866de95a8ceb2878e72b7745a`, SHA-256 `7fd4b1b09ddebd741a373cf31b5eb90b36c6d5ff26d7170327634dd9c9c980b3`. See the archived raw JSON.

## Reproduction of local stock checks

Provide an existing checkout of the official repo containing the upstream pin and an existing Formal Conjectures checkout at the exact commit, with its compiled Mathlib and toolchain. At most one checker instance should use a Formal Conjectures checkout at once.

```sh
bash replay_stock_local.sh /path/to/open-math-agents /path/to/FormalConjectures
```

The script copies only exact input Git objects from the pin into a fresh job directory (it does not edit the official repo or push anything). It then supplies the candidate reduction and invokes unchanged stock. It can likewise check the child against the locally staged parent. Local successful checks do not constitute an official online submission, and do not prove H2.

Third-party code in the H1 candidate: @ordinarybob's Frobenius count based on David Speyer is adapted from the Apache 2.0 Open Math Agents repository. Its precise source pin, scope, and changed exported declaration are described above and in the source. The required upstream [license](LICENSE-upstream.txt) and [notices](NOTICE-upstream.txt) accompany this copy.
