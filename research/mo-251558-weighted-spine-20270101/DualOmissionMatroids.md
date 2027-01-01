# Dual contact graph: exact minimum omissions and a matroid-intersection certificate

Wider / dot + GPT-6.2 Sol(max), 2027-01-01. Follow-on to [weighted spine parity](README.md), [auxiliary components](AuxiliaryComponents.md), and [endpoint roots](EndpointRoots.md). **This does not prove the unrestricted Costalonga or revised ST conjecture.**

The earlier contact-component theorem limited each spine site to at most two hubs. There is a different auxiliary graph that removes that limitation. Assume every hub has a private contact, and every hub that shares a contact has exactly three contacts. A hub with no shared contacts can have any contact count at least three. These are the row-level structural properties of [the thinning step in the existing R3.H2.R1 reduction](https://github.com/lefttosolve2/open-math-agents/blob/1f8f8b2f6dc0ef36981f23a0631383daf45cdb56/reductions/mo-251558.R3.H2.R1.lean); we make no upper bound on the number of hubs at a shared site. The new theorem is a minimum private-pair omission characterization and a sufficient certificate on that full contact structure, not a proof of the remaining official hypotheses.

## 1. Exact local minimum

Make an ordinary multigraph \(D\) with **shared sites as vertices**. Each hub with two shared sites and one private site gives one labelled normal edge of \(D\). A hub with one shared site and two privates gives a half-edge, attached at its shared site. There are no normal loops because a hub's three contacts are distinct, but parallel normal edges are allowed. A hub with only private contacts is dealt with separately. A component of the ordinary graph, with attached half-edges, corresponds to a component of \(B=G-E(P)\); an isolated all-private hub is also a separate component of \(B\).

In a connected ordinary component with \(v\) shared sites, \(e\) normal edges and \(h\) half-edges, the number of sites is \(v+e+2h\). A **private-pair packing** selects hubs and assigns exactly two distinct true contacts to each selected hub, with all selected contacts globally distinct and no hub repeated. Any site not assigned is called omitted for the purposes of this local count. A selected normal-edge hub needs at least one shared site, so there are at most \(\min(e,v)\) selected normal hubs and at most \(h\) selected half-edge hubs. It follows that at least
\[
   v+e+2h - 2\big(\min(e,v)+h\big)=|v-e|
\]
sites are omitted.

**Theorem.** This bound is attained, with the following characterization of all optimal omission sets.

* **Tree, \(e=v-1\).** Exactly one site is omitted, and it can be *any* site. If it is shared, root the tree there and assign every ordinary edge its child (farther endpoint) as its shared contact. If it is private to a half-edge hub attached at \(r\), root at \(r\), give \(r\) to that half-edge hub, and use the same child rule. If it is private to an ordinary-edge hub \(uv\), give that hub both shared sites \(u,v\), delete its edge, and root the two residual trees at \(u,v\); all remaining ordinary-edge hubs use their child. Other hubs keep their respective private contacts. An isolated shared-site vertex with attached half-edges is a tree of this type. Optimality uses every hub by the counting bound.
* **Unicyclic, \(e=v\).** No site is omitted. Orient the unique cycle cyclically, and all attached trees outward from the cycle; give each normal hub its private site and the head of its edge. Each shared site is given exactly once. A parallel double edge is a cycle of length two.
* **Overfull, \(e>v\).** Exactly \(e-v\) sites are omitted. Equality forces all half-edge hubs and exactly \(v\) normal hubs selected, all shared sites used by those normal hubs, precisely one shared site for each. Hence the omitted sites are exactly the private sites of the omitted normal hubs; the remaining \(v\) edges must have distinct representatives among their endpoints. Equivalently the remaining spanning graph has exactly one cycle in each connected component. Indeed an injective site assignment on \(v\) edges uses every vertex, so every connected component has as many edges as vertices; the unicyclic orientation gives the converse. Existence follows by taking a spanning tree of the original component plus any extra edge.
* **An isolated all-private hub with \(d\) sites.** The minimum is \(d-2\), with arbitrary \(d-2\) omissions. This covers \(d>3\), which the earlier component formulation did not use.

Thus exact equality is not merely an upper construction. For example, the three hubs with one private each and the same two shared contacts have \(v=2,e=3\), three parallel normal edges: their only optimum type omits one of the three **private** sites, not a shared site. This is the corresponding overlap pattern in the prior deficit-four framework.

## 2. Two matroids on eligible omissions

Fix a set \(Q\) of mutually nonconsecutive **interior** spine positions eligible for omission; either parity class of interior positions is a simple candidate. Initially keep both endpoints. Optionally one may pre-reserve an endpoint in a tree component (at most one per such component) as an *unowned retained* endpoint and use the synthetic closure of [EndpointRoots](EndpointRoots.md); it uses that component's quota without an interior skip. The description below applies to remaining quotas, and the total augmented cubic graph should have at least four vertices.

**Minimum-omission matroid.** A subset of sites is independent when it can be extended to an optimum local omission set in every component, allowing any nonprotected site for that extension prior to restricting the ground set to \(Q\).
- In a tree this is a rank-one uniform matroid on its sites; in a unicyclic component all sites are loops. An isolated all-private hub of size \(d\) gives a uniform rank-\(d-2\) component.
- In an overfull component only the private sites of the normal-edge hubs are nonloops. Identify such a site with its edge. Edges that can be given distinct representative endpoints form the **transversal matroid** of the endpoint incidence graph; its independent edge sets are the pseudoforests, and it has rank \(v\) here. A maximal optimum deletion set is the complement of a base. Therefore the minimum-omission matroid on these sites is the dual transversal matroid (the dual of this bicircular matroid). Independence of deletions can be tested directly: after removing the corresponding edges, is there a bipartite matching saturating the shared sites? Both directions follow because a \(v\)-edge transversal basis occupies every shared site.
- Take the direct sum over components and restrict to \(Q\). Asking for the original sum \(R\) of remaining local minimum quotas guarantees every component is at its full quota if the request succeeds; if restriction to \(Q\) destroys capacity, the test correctly fails. In the endpoint-reserved case the chosen tree already has no remaining quota, so its interior sites become loops for this test.

The relevant standard results are [Edmonds–Fulkerson, *Transversals and Matroid Partition*](https://doi.org/10.6028/jres.069b.016) and [Matthews, *Bicircular Matroids*](https://doi.org/10.1093/qmath/28.2.213).

**Quotient-forest matroid.** Each eligible position \(p\) gives a labelled edge between the \(B\)-components of the sites immediately before and after it. Both neighbors are retained when a subset of \(Q\) is omitted, because \(Q\) is independent along the spine. Choose independent edges of this multigraph in the usual graphic sense (no loops, no parallel two-cycle, no longer cycle).

**Certificate theorem.** If the two matroids have a common independent set of size \(R\), then \(P\) is not a longest \(s\)-to-\(t\) path. Use the chosen positions as the omissions and §1 to get a private-pair packing on all the retained owned sites. The compressed intervals have gap zero or one. Since the gap-one intervals project to a forest on the **original** \(B\)-components and the genuine hub pairs stay inside such components, an alternating cycle using only gap-one intervals would give a closed walk crossing some forest edge only once, impossible. The weighted spine parity theorem (and the endpoint extension if needed) gives a strict improvement.

The existence of this **specific type of certificate with fixed \(Q\)** is therefore decidable in polynomial time by [Edmonds' matroid intersection](https://doi.org/10.1016/S0167-5060(08)70817-3); the graph and matching independence oracles above are polynomial. This does not claim a generic polynomial longest-path algorithm, nor a proof that some eligible set \(Q\) works on every instance. It recovers the previous Rado forest test when each active component of the omission matroid has rank one.

## 3. Explicit higher-multiplicity fixture

On the 13-site spine \(0,\ldots,12\), take hub rows
\[
 \{1,7,11\},\{1,9,11\},\{1,8,11\},\{0,3,5\},
 \{5,10,12\},\{4,6,12\},\{0,2,4\}.
\]
Both shared sites 1 and 11 have multiplicity **three**, in a five-site odd incidence component not meeting either endpoint. Omit the private site 7 and its hub. On the other six hubs in row order the pairs are \((1,9),(8,11),(0,3),(5,10),(6,12),(2,4)\); the gap at 7 connects distinct components. Every hub has a private site, the whole graph has minimum degree three, and no consecutive spine sites share a hub. For this pairing the compressed gains are \(0,4,5,5\). Literal original-graph search finds 2,181 simple endpoint paths and an example visiting all 20 vertices. Component parity does not apply to the odd interior component; the old expanding-cover count also fails (all seven hubs are necessary, but there are only 13 sites). No exclusion of the separate closed-set certificate is claimed.

## 4. Audits

- `python3 audit_dual_matchings.py`: exact site-mask packing for 480 seeded dual components, including 223 overfull and 3,658 literal optimal omission masks; augmenting matroid intersection versus full subset search in 352 independently seeded ground sets (297 with an overfull component, 29 meeting the full quota), and direct lift enumeration for the fixture.
- `node audit_dual_ranks.js`: independent component-rank vs literal packing in 416 cases (169 overfull and 3,190 optimal omission masks); 224 brute intersection-size/rank-sum checks, 454 isolated-hub masks, and complete original path enumeration for the higher-multiplicity fixture.
- `lean DualSpineCounts.lean`: six small exact arithmetic lemmas with only standard axioms; not a Lean formalization of the graph argument or the cited algorithm.

No stock check or official submission is asserted. The remaining question for this method is when a suitable eligible set and full-rank forest choice are guaranteed, or when a certificate that allows equal-gain switches is necessary.
