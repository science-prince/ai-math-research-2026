# Quantitative order of the boundary-aware A284516 sequence

Let \(m\) be an admissible whole term: it is a positive integer that occurs
in some infinite valid sequence of distinct positive integers starting with
1. Denote by \(r(m)\) its one-based rank among such integers in numerical
order and by \(\pi(m)\) its one-based position in the exact greedy sequence,
which chooses the least unused term admitting a genuinely infinite
continuation. With \(\ell(m)\) denoting decimal length, we prove
\[
  \pi(m)=\Theta(r(m)),\qquad
  \max_{1\le j\le\pi(m)}\ell(a_j)\le\ell(m)+113.
\]
Consequently \(a_j=\Theta(j^\gamma)\) pointwise, where
\(\gamma=\log 10/\log\lambda\simeq 2.627448\) and \(\lambda\) is the
Perron root of the live digit graph. The length overshoot bound is safe,
not asserted optimal. Neither a limiting ratio nor an official verdict
is claimed. The decimal argument is a paper proof with an exact finite
graph check. Lean verifies the abstract bridge/counting/decoding lemmas,
not the combinatorial graph or the end-to-end decimal theorem.

The Dec. 10 comment by @ckpxgfnksd-max on upstream #149826 already
established the exact graph, sharp ten-digit lookahead, 100,000 terms,
qualitative universality, and a Perron asymptotic for the number of
admissible words. The boundary-aware argument of #187814 is another prior
candidate for qualitative universality. Earlier personal #329 independently
audited erroneous draft predicates and an exact continuation criterion.
These are credited, not repeated claims. See SOURCES.md.

## 1. Finite state and actual term boundaries

At the next digit position \(i\) and for each digit \(d\), put
\(g_d=d+1\). Retain its latest occurrence \(p\) if \(i-p\le g_d\),
recording the positive age \(i-p\) and whether position \(p-g_d\)
fails to hold \(d\) (including missing positions before the start).
The latter is the pending-right flag. The last 20 digits determine
this entire state because \(2g_d\le20\).

A proposed \(d\) at age less than \(g_d\) is forbidden. Every pending
digit at its deadline (age \(g_d\)) must be written now. Two different
due digits forbid all transitions. Writing \(d\) at age \(g_d\) matches
the older occurrence and supplies a left partner for the new one.
Otherwise the new occurrence needs its own future right partner.
Increment the surviving ages of the other digits and expire old
entries. A still-pending latest occurrence cannot be forgotten with a
missed deadline. Nor can an older occurrence go unmet: the next
same digit either came at exactly the required distance or the
deadline was already checked. These rules characterize all infinite
legal digit streams, explicitly including the neighboring-zero rule
when \(d=0\).

Let \(S\) be the state after the initial digit 1, and \(Z\) the
zero-state (only 0 is present, with age 1 and no pending obligation).
Then \(Z\xrightarrow{0}Z\), \(Z\xrightarrow{1}S\).
The finite program graph.cpp checks the whole reachable directed graph
from \(S\) with two edge routines. Let \(L\) be the states that can
reach \(Z\). Every state outside \(L\) has a verified finite
descending rank across all its edges, so \(L\) is precisely the
infinite-path part. Direct ranks give distances \(Z\to q\le23\)
and \(q\to Z\le25\) for all \(q\in L\); thus \(L\) is strongly
connected. Let \(V\) consist of states with a nonzero edge into
\(L\). Then \(S\in V\), \(Z\in V\), and each state in \(V\) has a
positive-leading path of length at most 26 to \(Z\).
The checks reproduce 7,828,624 reachable states, 14,643,537 edges,
2,703,421 live states, 5,813,772 live edges, and 2,447,111 viable
boundary states.

After a prefix of distinct positive whole terms, continuation is
possible exactly at a state in \(V\). Necessity follows from having
a nonzero next digit and an infinite path afterwards. Conversely,
take a positive-leading path to \(Z\), then repeatedly traverse
a cycle from \(Z\) through the edge labeled 1 and back to \(Z\).
It contains infinitely many nonzero positions. Cut before those
positions sparsely enough that the appended terms have pairwise
distinct lengths, each greater than any old length. The stream itself
is unchanged, so it remains legal. This proves true greedy
selection exists for every prefix from 1; every local condition in its
limit was already guaranteed by a finite extendable prefix.

A positive word \(w\) is admissible exactly when it labels a path
from some \(u\in L\) to some \(v\in V\). Necessity is immediate for
a later term; the first term 1 is represented by the \(Z\to S\)
edge. For sufficiency when \(w\ne1\), after the first 1 take a
positive-leading bridge to \(Z\), pad with zeros, and follow
a path to \(u\). Make that bridge a single distinct term longer
than \(w\) and 1. Emit \(w\), then extend from \(v\) with yet
longer terms. This criterion concerns whole terms, not bare
factors of a legal digit stream.

## 2. Synchronizing bridges

Fix a target term \(m\) of length \(\ell\) and a state \(u\in L\)
that accepts it and ends in \(V\). Then \(u\in V\). For each \(q\in L\)
choose \(T_q:Z\to q\) of length at most 23 and \(B_q:q\to Z\) of
length at most 25. Take \(T_Z\) empty, and strip any leading zeros
of other \(T_q\), since these are self-loops. For each current
boundary state \(s\in V\), fix a positive-leading \(R_s:s\to Z\)
of length at most 26.

A tag is a 16-digit word that returns \(Z\) to \(Z\). There are
1,395, confirmed by the separate literal-suffix replay; we use
distinct tags for the \(24\cdot26=624\) possible pairs of routing
lengths. Each admissible word \(w\) with \(|w|\le\ell\) admits some
path from \(u_w\in L\) to \(v_w\in V\). Form the bridge
\[
  R_s\ \mathrm{tag}(|T_{u_w}|,|B_{v_w}|)\ 0^h\
  T_{u_w}\ w\ B_{v_w}\ 0^{\max(20-|T_u|,0)}T_u.
\]
Choose \(h\ge0\) to make its total length \(\ell+113\);
this is possible since \(26+16+23+25+\max(20,23)=113\).
The word starts nonzero, is readable from \(s\), and ends at the
viable state \(u\). It is therefore a feasible next term if
unused. Different \(w\) give distinct bridges: strip the fixed
initial \(R_s\) and final suffix, read the fixed-length tag,
and strip leading zeros (the remaining \(T_{u_w}wB_{v_w}\)
starts nonzero). The two lengths encoded by the tag decode \(w\).
The core parsing argument is checked in Lean.

If *any* such bridge has already appeared, its last at least 20
digits determine the same endpoint \(u\) regardless of the
starting state at that occurrence. Hence at that point \(m\) was
eligible as the next term whenever it was still unused. This is
why the used bridges can be counted by their successors.

## 3. Charging and rank distortion

Let \(A(n)\) be the number of admissible terms with length at most
\(n\). While \(m\) is missing, the above injection provides
\(A(\ell)\ge r(m)\) bridges feasible at the current boundary if unused.
If the latest previous term is a used bridge, \(m\) is eligible
now, so the next term is no greater than \(m\). Otherwise every used
bridge has already been followed by a distinct term strictly
less than \(m\): at that earlier step \(m\) was available, it
was not selected, and greediness took a smaller term.
There are at most \(r(m)-1\) such successors, so a bridge is still
unused. The next term is at most that bridge, hence has at most
\(\ell+113\) digits. This also bounds the term when \(m\) first
occurs. If the first \(A(\ell+113)\) terms omit \(m\), applying
the bound to the next term contradicts distinctness within those
\(A(\ell+113)\) possible values. Consequently
\(\pi(m)\le A(\ell+113)\) and the stated prefix length bound holds.
The two abstract arguments are checked as bridge_bound and
bounded_prefix_hits in Lean (the Lean sequence is zero-indexed).

To compare \(A(\ell+113)\) with \(r(m)\), for \(\ell\ge27\) take
\(h=\ell-26\). Every length-\(h\) prefix of an admissible word
of length at least \(\ell\) can be completed in at most 25 additional
digits to reach \(Z\in V\), using its entering state in \(L\).
That completion is admissible and has length at most \(\ell-1\).
Different fixed-length prefixes give distinct completions.
The number of such prefixes is at most \(A(\ell-1)\), and thus
\[
  A(\ell+113)\le
   \left(1+\sum_{j=26}^{139}10^j\right)A(\ell-1).
\]
Since \(r(m)>A(\ell-1)\), this bounds \(\pi(m)\ll r(m)\).
Adjust the constant to cover the finitely many shorter lengths.
Conversely, before choosing \(a_i\) some admissible value \(m\)
among the first \(i\) ranks is unused. The bridge bound then gives
\(r(a_i)\le A(\ell(m)+113)\ll r(m)\le i\). At \(i=\pi(m)\)
this proves \(r(m)\ll\pi(m)\), completing the two-sided comparison.

## 4. Pointwise power law

Let \(M\) be the adjacency matrix of \(L\), counting labeled edges.
It is primitive, since \(L\) is strongly connected and \(Z\) has a
self-loop. Each length-20 positive-leading prefix in \(L\) has an
endpoint determined by its digits alone. Let \(c\) count these
distinct prefixes by endpoint and \(v\) indicate \(V\).
The number of \(n\)-digit admissible terms for \(n\ge20\) is
\(cM^{n-20}v\): fixed starting state and label word yield a
unique path, and the length-20 prefix prevents duplicate counting
over starting states. Both vectors are nonzero. The usual
Perron–Frobenius theorem gives \(A(n)=\Theta(\lambda^n)\).
It follows by sandwiching \(m\) between successive powers of ten
that \(r(m)=\Theta(m^{\log_{10}\lambda})\); combining with the
rank distortion proves the pointwise power law.

The graph replay refines the explanatory exponent with exact
integer Collatz–Wielandt ratios; their approximate reciprocated
logarithms range from 2.6274477699 to 2.6274478535. The
asymptotic statement uses the exact graph's Perron eigenvalue,
not decimal rounding or any extrapolation from a finite greedy run.
