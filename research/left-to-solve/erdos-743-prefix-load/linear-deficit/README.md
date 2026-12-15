# A linear host-size saving for the load-capped tree prefix

This addendum replaces the host-size hypothesis of the base theorem. It
does not replace its scope: this is a finite prefix with an explicit load
cap, not the full tree packing conjecture, an official registered subgoal
or a priority claim.

## Checked statement

For any m ≥ 2 and independently chosen trees of orders 2 through m, with
no degree constraint, a packing in the complete n-vertex host exists
with union maximum degree ≤ m−1 as soon as

    max(0, 10m−n−2)² ≤ 66m²,

or equivalently, in ordinary real-number notation,

    n ≥ ⌈(10−√66)m⌉ − 2.           (10−√66 ≈ 1.87596159536)

This is `Prefix62.threshold` in Gain62.lean. The checked statement uses
natural subtraction and the squared condition; the real notation is an
elementary interpretation. `rational_host` uses the slightly stronger
integer condition 469m ≤ 250(n+2). `linear` gives the parameter form:
q ≥ 0, 2m ≤ n+2+q, (8m+q)² ≤ 66m². The formerly required (q+3)² < 8m
and 10q ≤ m do not occur. One may now take q = ⌊√(66m²)⌋ − 8m.
The union is simple and has exactly m(m−1)/2 edges, and
`linear_residual` preserves the degree and common-neighbour guarantees
of the base theorem.

At m=10,000 the former sufficient threshold was 19,719, while the new
one is 18,758, a saving of 961 host vertices. The numbers compare these
two sufficient conditions, not lower bounds on what any packing needs.
The example here is arithmetic, not a simulation of a 10,000-tree input.
Only the uniform cap m−1 is known to be sharp in this argument, by the
star example (`sharp_unordered` in the base archive).

The representations (`Built`, `Schedule`, `Packing`, `Simple`) and their
paper interpretation are unchanged from the base README. In particular,
each tree has its own injection into a common host; images of different
trees may share vertices, not undirected edges.

## Reserving future centres

Work downwards. Before order k, let t=m−k, B=t(m+k−1) and
L=m−⌊k/2⌋. The total old load is at most B. The old argument used a
single global averaging condition B < n(t+1) to put the highest-degree
tree vertex on a host site of load ≤ t. That condition, imposed even
near the beginning, caused a square-root restriction on q.

Instead, choose q distinct host sites in advance. At step t keep exactly
max(0,q−t) of them completely unused. The invariant is `Centres`; the
current tree centre means any maximum-degree vertex, not the tree's
metric center. There are two cases.

* **Early, t < q.** Remove all the remaining reserved sites temporarily.
  Even on the smaller host a nonempty growth core exists. Reinsert the
  next reserved site c: it has no old edges, so it can use every site of
  the core. Conversely all previous choices within the core remain
  legal (`add_clear`). Embed with the maximum-degree vertex at c, and
  avoid the remaining reserved sites entirely. They therefore still
  have load zero, not just low average load.
* **Late, t ≥ q.** All reservations have been released. Here
  m+k−1 ≤ n+1 and t<n, so B ≤ t(n+1) < n(t+1). The base peeling lemma
  now finds a suitable low-load site directly.

In either case, the other tree vertices have degree ≤ ⌊k/2⌋ and go to
sites of load < L. The base marked embedding and degree calculations
preserve the cap m−1. See `get_pool`, `reserved_step` and
`reserved_complete`.

## Why a nonempty growth core remains

Use an active host of size a. The fee is f(i)=min(L,max(0,i+1−k)).
The base core lemma peels high-load sites. Its growth budget is
2B < T, where T=2 Σ_{i=1}^a f(i). Put A=m+t, D=a+1−k. In both
cases D≥L=⌈A/2⌉, so

    T = L(L+1)+2(D−L)L,
    4T ≥ 4DA+2A−A².

In the early case a≥n−q. Since (8m+q)²≤66m² implies 8q≤m,
we have 4D+4≥3A and 8t+8≤A. Consequently

    4T ≥ 2A²−2A,     8B ≤ 16tA ≤ 2A²−16A < 4T.

The second budget for the base core lemma can here use R=L, since
T≤2aL. Any surviving site suffices to witness nonemptiness; the actual
marked site is the unused site reinstated afterwards.

For the late case a=n, so D≥A−1−q and
4T≥3A²−(2+4q)A. The separation in GainBudget62.lean uses the identity

    44(3A²−(2+4q)A−8B)
      = (22t−10m−4q+6)² + 16(66m²−(8m+q)²) + 32m+48q−36.

The right side is positive for m≥2. Thus the growth budget is strict in
both cases. All differences displayed as signed arithmetic are checked
in Lean by moving negative terms across equalities or using explicit
bounds for natural subtraction.

## Replay

Requires the base archive `Erdos743-prefix-load.zip`, SHA-256
`122ab0e7fb945b8d1631258eba40dbc9b498fc5a62bcb1263c39b7f0a1cf0355`.
With the base archive in the parent directory and the contents of this
addendum unpacked into `linear-deficit/`, change to that directory and run:

    sha256sum -c SHA256SUMS
    python3 -I -B replay.py

Alternatively pass `--base PATH_TO_BASE_ZIP`. Use Python 3.10+ and
the Lean 4.33.1 distribution with `lean` and `leanchecker` on PATH.
Only the eight Lean sources from the hash-pinned base archive and the
three new local Lean sources are staged in an empty directory. The
script rebuilds them under strict flags, checks standard axiom reports
for ten endpoints, replays all eleven modules, and then runs independent
integer and packing examples. No base scripts or cached project binaries
are executed. See replay.log; elapsed times vary.

This uses Lean Init only. It does not discharge the tail assumption of
the base archive or provide a checked equivalence to Mathlib's tree or
packing predicates. The published proof context and qualifications in
the base README continue to apply.

