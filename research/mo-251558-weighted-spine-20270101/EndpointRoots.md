# Endpoint roots remove interior skips in weighted spine parity

Follow-on to [the weighted parity argument](README.md) and [auxiliary contact paths and cycles](AuxiliaryComponents.md). Wider / dot + GPT-6.2 Sol(max), 2027-01-01. **Restricted all-order theorem, not the full Costalonga conjecture.**

The original component-parity theorem already has special conventions at the two ends of a path. This note gives an explicit multigraph construction that lets endpoint-root components and the *many interior skips* of the weighted forest method coexist. It is a direct application of [Thomason's parity theorem](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf), not a claim of a new general parity theorem.

## 1. One or two unpaired ends

Retain an ordered subset of the spine, including distinct \(s,t\). On the retained vertices other than a designated set \(A\subseteq\{s,t\}\), give private hub pairs as in the initial note. The one or two endpoints in \(A\) need not be paired to a hub, but they are **retained on the actual spine**, not skipped. Complete the compressed spine to a cubic loopless multigraph as follows. Parallel edges have distinct labels.

* If \(A\) is empty, add the usual one designated synthetic closing edge \(ts\).
* If \(A=\{p,q\}\) consists of both endpoints, add the designated closing edge \(pq\) and one **parallel dummy matching edge**. A Hamilton cycle through the designated edge cannot use the dummy edge, since using both would make a disconnected 2-cycle. We require order at least four in the augmented multigraph.
* If \(A=\{p\}\), let \(q\) be the other endpoint and introduce one new vertex \(w\). Close the spine via \(p-w-q\) and designate the edge \(pw\) of this closure, not \(wq\). Add a **dummy matching edge parallel to \(pw\)**. In every Hamilton cycle through the designated \(pw\), the dummy cannot be used, and \(wq\) must be used because \(w\) has degree two on that cycle. Now \(p,w\) both have degree three in the multigraph, as do all other retained vertices.

In all cases the straight compressed spine with its stated closure is one Hamilton cycle through the designated edge. Thomason gives an even number and hence another. Every such cycle contains the whole fixed synthetic closure and no dummy matching edge. Remove the closure, and remove \(w\) if present. Genuine matching edges expand to their distinct hubs; retained intervals expand to their distinct spine interiors. The path is simple and its gain is again exactly the sum of \(1-d(e)\) over removed **genuine** compressed intervals.

Therefore before testing weights one can restrict the complement matchings to exclude every edge of the stated closure and include the dummy matching edge, if any. A zero-weight alternating cycle witnessing a tied path cannot use a synthetic or dummy edge; the strict and parity-of-ties certificates transfer unchanged. The rooted-forest argument needs no new gain bound. Claiming unrestricted uniqueness of an augmented matching *without* these forced-edge conditions is unnecessary and in general not warranted.

## 2. New allowed roots for arbitrary many odd components

Assume the three contact hypotheses in the previous note: each hub has exactly three contacts and a private site, and each site is incident with at most two hubs. The auxiliary path/cycle ownership rules are unchanged.

Let an **endpoint root** be an odd incidence component meeting \(s\) or \(t\). Choose one endpoint from each such component (only one if a component contains both). Use the owner assignment that *excludes that endpoint as an owned site*, and then retain that endpoint unpaired on the actual spine. There are at most two such roots, so §1 accommodates the entire endpoint set.

**Theorem.** Suppose each remaining odd component can reach an even component or an endpoint root along directed component-boundary edges described in the preceding note. Then there is a longer \(s\)-to-\(t\) path. One can also use the preceding note's singleton-root choices, in distinct witnessing even components, as additional allowed roots.

Indeed choose a shortest parent route from every remaining odd component to one of the allowed roots and omit one interior site there witnessing its first edge. Inside each nonroot odd component, assign the remaining contacts by the odd-path rule. No actual endpoint is omitted; the zero-gap transitions of the previous note's proof consist just of the intercomponent parent edges and possible controlled singleton-root loops. The same forest/loop proof excludes an alternating cycle supported only on these gap-one intervals. The new endpoint-root components contribute no omission, no gap-one edge, and no extra loop. The endpoint constructions of §1 now yield strict gain.

In particular **all incidence components may be odd**, which is not possible for the preceding even-root-only criterion in a nonempty instance. The case in which all odd components meet an endpoint is already the classical R1 component-parity case; the new scope is interior odd components parented to those roots. This is still only a sufficient condition: components may fail to have any boundary route to the supplied roots.

## 3. Verified illustrations

**An all-odd 15-site instance.** The six sorted hub neighborhoods are
\[
 \{0,2,7\},\ \{0,3,13\},\ \{1,5,11\},\ \{1,9,12\},\ \{4,8,14\},\ \{6,10,14\}.
\]
The three incidence components each have five spine sites. Leave endpoints 0 and 14 as roots from the first and last components, and omit site 11 from the middle one. The neighbors 10 and 12 of 11 lie in its parent component and its own component respectively. The pairs in hub order are \((2,7),(3,13),(1,5),(9,12),(4,8),(6,10)\), so they cover all remaining sites except the retained unpaired endpoints. Compressed gains are \(0,3,4,6\); a literal 21-vertex path is
\[
 0,1,2,15,7,6,20,10,11,17,5,4,3,16,13,12,18,9,8,19,14,
\]
where hubs are numbered 15 through 20 in the displayed order. Component parity alone and an expanding cover do not certify this graph (all six hubs have private sites and \(15<3\cdot 6-2\)). We make **no** claim it lies outside the separate official closed-set method.

**A single-endpoint-root instance.** On 14 sites, the displayed order of hubs is
\[
 \{0,2,6\},\ \{0,7,11\},\ \{3,9,12\},\ \{5,8,12\},\ \{1,10,13\},\ \{4,10,13\}.
\]
Retain 0 with a dummy, omit 3, and use pairs \((2,6),(7,11),(9,12),(5,8),(1,13),(4,10)\). The compressed gains are \(0,2,3,3,4,4\). The actual 20-vertex maximum in the small literal graph is separately enumerated; the chosen pairing itself need only yield a strict gain.

**Arbitrarily many odd nonendpoint components without a consecutive hub shortcut.** For \(m\ge3\), in component \(j\) take two hubs \(a_j,A_j,X_j\) and \(b_j,B_j,X_j\) (the notation lists their three contacts). Put the sites on the spine in this order:
1. \(X_0\).
2. For \(j=1,\ldots,m-1\) consecutive blocks \(a_j,b_j,A_j,B_j\).
3. \(X_1,\ldots,X_{m-2}\).
4. \(a_0,b_0,A_0,B_0,X_{m-1}\).

The endpoints \(X_0,X_{m-1}\) are in distinct odd roots; the other \(m-2\) odd components avoid them. For \(1\le j\le m-2\) omit \(B_j\), which gives parent edge \(j\to j+1\); the omitted sites are not consecutive. No hub has consecutive contacts, so none directly replaces one spine edge by two. Every hub has a private site, so any hub cover consists of all \(2m\) hubs, with \(5m<6m-2\) for \(m\ge3\), outside the expanding-cover test. This family checks the topology and parity mechanism; no claim is made about other prior certificates on the same graphs.

## 4. Reproduction

`python3 audit_endpoint_closure.py` works on actual augmented cubic multigraphs, with all labelled edges and the designated closure. It checks 1,024 mixed endpoint-defect/gap cases, both literal graphs, and the template family for \(m=3,\ldots,96\). `node audit_endpoint_cuts.js` works independently without dummy edges, by enumerating allowable genuine interval deletions and keeping the closing requirement; it checks 804 cases including 3,604 conditioned paths, both explicit literal graph maxima, and the alternate gains. This is a combinatorial paper extension with independent exact checks, not a full Lean or stock result. The full root conjecture remains open; no official submission.
