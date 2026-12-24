# Quantitative order of the boundary-aware A284516 sequence

**Result:** Let (m) be any positive integer occurring as a whole term in
some infinite valid sequence of distinct positive integers starting with 1.
Write (r(m)) for its one-based rank among all such integers in numerical
order and (pi(m)) for its one-based occurrence index in the exact greedy
sequence. The latter chooses the smallest unused positive integer admitting
a genuinely infinite extension, not merely passing immediate digit checks.
Then
[
pi(m)=Theta(r(m)),qquad
max_{ 1le jle pi(m)}operatorname{digits}(a_j)
   le operatorname{digits}(m)+113.
]
Constants are independent of (m). In particular the mostly irregular
greedy sequence has pointwise growth
[
a_j=Theta(j^gamma),qquad
gamma=rac{log 10}{loglambda}simeq 2.627448,
]
where (lambda) is the Perron root of the standard live digit graph.
The rigorous description of the exponent is the Perron root; the decimal
shown is only illustrative. See the proof below and REPLAY.log for a
higher precision value. The +113 is an explicit safe bound, not claimed
optimal. This is a paper proof with exact finite graph certification and
Lean verification of the abstract charging, hitting-time, and bridge
decoding lemmas. It is **not** an official proof submission.

Prior work matters: the published Dec. 10 comment on upstream #149826
already gave unquantified universality, the digit graph, its size, the
growth exponent of admissible-word counts, a sharp lookahead bound, and
100,000 terms. The present result is a quantified location theorem and
pointwise order estimate for the greedy permutation, not a new claim to
those previous results. See SOURCES.md.

## 1. Audited finite graph and term boundaries

At next position (i), for each digit (d) let (g_d=d+1).
Remember its latest occurrence (p) if (1le i-ple g_d). Store age
(i-p) and whether position (p-g_d) fails to supply a matching digit.
A missing earlier position also fails. Call this bit the pending-right
flag. The last 20 digits, with absent positions below the start, determine
this state: the two positions inspected are at most (2g_dle20) back.

The next (d) is forbidden at age (<g_d). At age (g_d), a pending
digit must be read now. Two distinct such requirements forbid every
digit. A newly read digit has a matching left neighbor precisely when
its old age was (g_d); update its age to 1 and set the pending flag
accordingly. Other ages are incremented, discarding entries past their
deadline. These transitions exactly detect every too-close equal pair
and every left-unpaired occurrence whose right deadline passed. Older
occurrences cannot create an unrecorded unmet deadline: successive
equal occurrences are at least (g_d) apart, so an older outstanding
requirement either already failed or was met upon appending the next
occurrence. Thus infinite allowed paths from the initial state after
the first digit 1 are exactly infinite streams starting with 1 obeying
all distance rules. This includes (d=0), which needs a neighboring
zero, not exclusion of zeros.

The exact program graph.cpp generates the reachable graph from that
initial state (S), confirms its whole transition table by a second
edge calculation, and checks an earlier predecessor for every other
vertex. State (Z) is the one with only digit 0 present, age 1,
not pending. It has a 0 self-loop and goes to (S) on a 1. Backward
distances to (Z) identify the basin (L). Every state outside (L)
is in the finite-path complement: an exact decreasing rank along all
its edges follows from sink removal and is checked on the full graph.
Thus precisely (L) can begin an infinite path. Further, for every
state in (L) the graph from (Z) finds a path of length at most 23,
and every state in (L) can reach (Z) in at most 25. In particular
(L) is strongly connected, and (Z) has a closed walk with a nonzero
digit (read 1, then reach (Z) again). Define (Vsubset L) to be
exactly the states with a nonzero edge remaining in (L). From each
state in (V) there is a positive-leading path to (Z) of length at
most 26. The initial state (S) is in (V).

For a fixed prefix of positive distinct whole terms already appended,
its endpoint admits a further infinite sequence of positive distinct
terms exactly when it is in (V). Necessity: the next term has a
nonzero first digit and its infinite continuation stays in (L).
Sufficiency: take the positive-leading path to (Z) and repeat
the nonzero cycle just described. Cut the resulting stream at
successive suitably distant nonzero positions, so the first new term
and each later term is longer than every previously appearing term.
These cuts preserve the digit stream and assure distinctness.
Hence true greedy selection is well-defined at every prefix from 1.
The resulting infinite word is valid, since each distance/deadline
condition is witnessed in a finite prefix that had some valid infinite
extension.

An admissible positive word (w) is therefore exactly one that labels
a path from some (uin L) to some (vin V). For necessity, take the
path of its actual occurrence in a valid word. The special first word
1 is covered by the (Z	o S) edge; (Z) is also reachable from (S).
For sufficiency, from (Sin V) take a positive-leading path to (Z),
pad with many 0 self-loops, and go to (u). Regard this whole bridge
as a single second term of length greater than 1 and (|w|).
Then read (w) and continue from (v) using yet longer terms.
If (w=1), it is already the first term instead. The path description
does not treat a zero-leading word or a bare factor as a term; in
particular 30 is not admitted.

Exact finite checks: 7,828,624 reachable states, 14,643,537 edges,
2,703,421 live states, 5,813,772 live edges, and 2,447,111 viable
term-end states. The other 5,125,203 states have longest paths
of length at most nine. These graph totals reproduce the prior
public comment and are not claimed as new findings. The new bound
uses the exact routing radii and short tags below.

## 2. Many synchronizing bridges with bounded extra length

Fix the sought term (m), of length (ell), and choose a state
(uin L) from which its word runs to (V). For each graph state
(qin L) fix paths (T_q:Z	o q) of length at most 23 and
(B_q:q	o Z) of length at most 25. Take (T_Z) empty; for every
nonempty (T_q), strip initial zeros if needed (a 0 loop fixes (Z)),
so (T_q) starts nonzero. At each current boundary (sin V) fix a
positive-leading (R_s:s	o Z) of length at most 26.

Use a 16-digit return word from (Z) to (Z) as a tag for each
pair ((a,b)) in ({0,ldots,23}	imes{0,ldots,25}), with
distinct tags. There are enough: 624 are required and the independent
literal-window search counts exactly 1,395 length-16 return words
(REPLAY.log; the graph replay only needs to certify at least 624). Given an arbitrary admissible word (w) of
length at most (ell), choose endpoints (u_win L, v_win V) with
an admitted path labeled by (w). Form the single positive word
[
 R_s mathrm{tag}(|T_{u_w}|,|B_{v_w}|) 0^h T_{u_w} w B_{v_w} 0^{max(20-|T_u|,0)}T_u,
]
choosing (hge0) to make total length (ell+113). Existence of
the padding follows from
[
26+16+23+25+max(20,23)=113.
]
Every component is an allowed walk from the preceding state. The
result is a valid next candidate provided it has not already been
used, because it starts nonzero and ends at (u), which lies in (V)
since it accepts the positive word (m) with viable endpoint.

For fixed (s,m,ell) this map is injective in (w): strip the fixed
initial (R_s) and final suffix; read the fixed-length tag to obtain
the two routing lengths. Strip all zero padding, because the remaining
(T_{u_w}wB_{v_w}) starts nonzero. Finally strip the routed lengths
on the left and right to recover (w). In particular the code does
not need to identify (u_w,v_w), only the lengths. The core parser
step is the Lean theorem bridge_strip_injective.

At *any* other occurrence of such a bridge as a greedy term, its
last at least 20 digits agree with the fixed synchronization suffix
(0^{max(20-|T_u|,0)}T_u). Those 20 digits determine the state
(u), so (m) is a feasible next candidate if unused. This is the
property which makes each spent bridge chargeable below. It does
not require that the rest of the bridge also parses the same way at
its other occurrence.

## 3. Charging spent bridges and deducing the hitting bound

Write (A(n)) for the number of admissible positive words of length
at most (n). Assume (m) has still not occurred. At the current
boundary (s) there are (A(ell)ge r(m)) distinct bridges constructed
above. There are at most (r(m)-1) used bridges unless the *last*
previous term is itself a bridge: every earlier used bridge was
followed by an admissible distinct term (<m), because (m) was then
unused and eligible and greediness chose at most (m). Distinct
used bridges have different successor terms. If the last used term
*is* one of the bridges, just choose the bound from (m) being
currently eligible. Otherwise there is an unused bridge, so the next
term has at most (ell+113) digits by greediness. This reasoning
also bounds the step at which (m) first occurs (and the initial
term satisfies the bound itself).

If (m) did not occur among the first (A(ell+113)) terms, the
first (A(ell+113)+1) terms would all have at most (ell+113)
digits. They are distinct and admissible, a contradiction. This proves
(pi(m)le A(ell+113)) as well as the prefix maximum bound. The
Lean theorems bridge_bound and bounded_prefix_hits prove this
abstract charge and count, including the separate last-previous-term
case and correct zero/one-based conversion.

For completeness, the inequality (A(ell+113)ll r(m)) is elementary
from the same graph, without using the exact Perron root. If
(ellge27), any prefix of length (h=ell-26) of a longer
admissible word can be completed to an admissible word of length
at most (ell-1): use its original entering state and reach
(Zin V) from its endpoint in at most 25 digits. Different prefixes
of this fixed length give different completed words. There are thus
at most (A(ell-1)) such prefixes and at most
[
 igl(1+sum_{j=26}^{139}10^jigr) A(ell-1)
]
 admissible words of length at most (ell+113).
Since (r(m)>A(ell-1)), the desired uniform bound follows. Use the
maximum finite ratio over the remaining lengths for the small cases.

Conversely, before taking term (a_i) there is some unused admissible
(m) among the first (i) values in numerical rank. Apply the bridge
bound, so (a_i) has at most (operatorname{digits}(m)+113)
digits. Consequently
(r(a_i)le A(operatorname{digits}(m)+113)ll r(m)le i).
Taking (i=pi(m)) gives the other direction, proving
(pi(m)=Theta(r(m))).

## 4. Pointwise growth

Let (M) be the adjacency matrix of (L), counting digits as labeled
edges. It is primitive (strongly connected with the loop at (Z)).
For an admitted positive-leading prefix of length 20, the state at
its end is determined by the digits alone, independent of starting
state. Count those prefixes by endpoint in a row (c), and let (v)
be the indicator of (V). For (nge20), exactly
(c M^{n-20} v) distinct admissible (n)-digit words are counted;
each fixed starting endpoint gives unique continuation per label word.
Here (c,v) are nonzero. Standard Perron–Frobenius gives
(A(n)=Theta(lambda^n)), since (lambda>1).
Between two successive powers of 10, the count through (x) is
sandwiched by two such length counts. In particular (r(m)=
Theta(m^{log_{10}lambda})). Combining this with the rank distortion
gives (a_i=Theta(i^{1/log_{10}lambda})). This transfer from
the known admissible-word spectrum to pointwise greedy order is the
new step. It is not a limiting ratio or a natural-density result.

The stored integer vector (z) is reproduced by graph.cpp's 180
deterministic normalized power iterations; exact rational row ratios
((Mz)_i/z_i) bound (lambda) by Collatz–Wielandt. No approximate
numerics determine any of the graph, tag, or hitting claims.
