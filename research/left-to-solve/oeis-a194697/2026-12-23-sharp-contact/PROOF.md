# A194697: one base count, the exact corner window, and its first deficit

Original queue #70, the narrow D-toothpick triangle. Write (a(n)) for
the increment `narrowCount n` in the [registered model](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a194697.lean),
and (c(n)) for the corner increment `cornerCount n`. The statement on
[OEIS A194697](https://oeis.org/A194697) identifies (2c(n)) with the
putative limiting sequence of increments after powers of two.

**Result.** It suffices to establish just the offset-one case: the
registered eventual statement for every (nge1) is equivalent to
(a(2^j+1)=4) for all sufficiently large (j). More quantitatively, let
(h=2^kge8, N=2h, r=lceil h/3
ceil). At any such individual (N)
where (a(N+1)=4),
[
 a(N+t)=2c(t)quad(1le tle 2r),qquad
 2c(2r+1)-a(N+2r+1)=
 egin{cases}
 2^{(k-1)/2},&k	ext{ odd},\
 3,2^{k/2},&k	ext{ even}.
 end{cases}
]
Before the first deficit the entire birth edge set is exactly the union
of the two positioned corner birth sets. At the first deficit there are
two distinct mechanisms: duplicate anti-diagonals for odd (k), loss
of both outward choices at already joined seam tips for even (k).
Thus the pointwise window is sharp, asymptotically of length (N/3),
not an unbounded range for a fixed (N).

This is a paper proof, with strict Lean auxiliary arithmetic/projection
lemmas and separate exact replay. It does not independently prove the
offset-one count for all large (j). The existing [A194443 proof batch
#263293](https://github.com/lefttosolve2/open-math-agents/pull/263293)
claims the broader collection of 13 counts, including the offset-one
count. That batch was still open on this check; it was not rerun here and
is not taken as an official accepted independent proof. The prior
[A194697 reduction #327004](https://github.com/lefttosolve2/open-math-agents/pull/327004)
shows the corner transfer from two snapshot hypotheses for (t<h/2).
We credit its snapshot insight, and #263293's global no-crossing and
Pascal-front argument. The new work is the scalar equivalence, the
wider exact window and the first-deficit theorem with its two formulas.
No priority claim across all literature or new official PR is made.

## 1. Front births and the snapshot rule

An eligible tip is a degree-one vertex in the active wedge. Its outgoing
heading turns by ±45° from its incoming heading. A proposal is free if it
does not duplicate any existing edge or cross an existing diagonal; the
rule adds the free proposals except pairs of opposite diagonals in the
same unit cell. Point equality is exact.

In the narrow process, every stage's free proposals are added, and every
such proposal comes from a vertex newly reached at the last stage. Here
is the induction. If a degree-one source predated the last stage, its
previous degree and unique incident edge were the same by monotonicity
of degrees. A proposal free now was also free then (no old blocker can
be removed), and if the previous free proposals were simply added it
cannot be free now. Thus the free proposals come only from fresh
vertices, each with its incoming edge born in the previous stage.
At the seed, the initial active vertex is the forward tip of a diagonal.
Inductively all newborn incident edges in a stage have the same
type, axial or diagonal, alternating with the stage, and all new vertices
have the same checkerboard parity (x+ymod2): an axial edge flips
parity and a diagonal preserves it. So if the new free proposals
are diagonals, both endpoints of every one have the same common
checkerboard parity. The other diagonal in the same cell has the
opposite parity, and cannot be free in the same stage. If the proposals
are axial there can be no crossing. This proves the induction, with
stage 1 the single seed. For the corner, stage 0 has just one active
exposed source, the origin with incoming east; the far end is inactive.
Its first proposals are diagonals of common parity. Exactly the same
argument applies to the births from then on. In either case a free
new edge admits an oriented ancestor walk of consecutive births from
the seed/root. All steps move by at most one in both coordinates.

For the narrow process put (H=x+y). At stage (2j-1) the height cap
is (3j-1), and at (2j) it is (3j). Indeed each diagonal increases
height by at most 2, each axial edge by at most 1, and the first
diagonal is the seed from ((0,0)) to ((1,1)). Only the prior
maximal-level tips can give a new endpoint on the cap. All maximal
diagonals point northeast; all maximal axial edges point north or east.
An axial maximal edge has new endpoint above the old cap, and the
crossed endpoints of a maximal northeast diagonal are both above the
old cap. Therefore the indicated maximal moves are free. All front
vertices are in the active wedge: at odd stage (2j-1) their possible
coordinates are ((j+i,2j-1-i)), (0le ile j-1); at even stage
(2j) they are ((j+i,2j-i)), (0le ile j). In particular such a
maximal endpoint is new, has degree one exactly when there is one
parent, and degree two when there are two parents.

The exposed maximal odd-level indices at (2j-1) are thus exactly
(inom{j-1}{i}mod2=1). This is the singleton row at the seed,
one Pascal addition mod 2 at every axial step, and one-to-one
diagonal copying at the following odd step. At (j=h=2^k) the row
(inom{h-1}{i}) is all odd: over (mathbb F_2),
((1+X)^{h-1}=(1+X^h)/(1+X)=1+cdots+X^{h-1}).
Consequently every active point on the levels (3h-1,3h) is occupied
at snapshot (N=2h). A degree-one point on the top level can only
be the right tip (R=(2h,h)) with incoming east or its reflection
(L=(h,2h)) with incoming north. Every edge at this snapshot has
both endpoint heights at most (3h) and their sum strictly smaller
than (6h): earlier stages have heights at most (3h-1), and
the stage (N) births are axial, so their two endpoint heights
cannot both be (3h).

At the two extreme tips the four diagonal offers are all free. Their
endpoint-height sums are at least (6h), so neither an old duplicate
nor an opposing diagonal exists. Their targets are either above the
old cap, or outside the active wedge: for R they are
((2h+1,h+1)) and ((2h+1,h-1)), with the analogous reflected pair
for L. These four edges are distinct for (hge8). No eligible
nonextreme source can offer any one of them because its other
endpoint is inactive or not yet a vertex. If (a(N+1)=4), then
they are all the free proposals. A nonextreme eligible tip's
other offers are not old duplicates: the only old incident edge
is the one it came from, and the turn does not go back. Hence every
such offer is a diagonal permanently blocked by an old opposing
diagonal. This establishes the exact snapshot input needed below.
In particular, no off-front growth assumption at stage N was
needed, and further occupation of an old non-tip cannot make it
a tip.

## 2. The corner interface and the cone before first contact

Use the right chart ((x,y)mapsto R+(x,y)) and the left chart
((x,y)mapsto L+(y,x)). Write (S=x+y) in local coordinates.
Within coordinate radius (t_*=2lceil h/3
ceil+1le h), the
global active wedge becomes just (xle2y) in either chart: the
remaining inequality (y-2xle3h) is automatic, and the given
chart cannot meet the inactive global origin. These chart
coordinate bounds follow from the ancestor walks.

The small corner initially has the staircase of the registered
model, a single active degree-one source at the origin, and no
old edges above (S=0). Every old edge has strictly negative sum
of endpoint heights. For an active point with (-1le Sle0)
in a radius-(t) box, ((x,y)=(-y,y)) or ((-1-y,y)) with
(yge0). A staircase of length (mge t+1) already occupies
every such point. Its far endpoint is inactive and cannot meet
the growth within (t). Thus the corner growth for the first (t)
steps does not depend on the truncation length (mge t+1).

The same upper-wall interface holds in the translated narrow snapshot:
the chart origin has the same incoming edge, active lower-interface
points with heights (-1,0) are occupied by the front result of Section 1, and
an old edge has negative sum of local endpoint heights. Both copies
therefore have the same eligible origins at step 1, with outgoing
northeast/southeast. Thereafter an eligible source using a newly
added edge must have (S>0). In fact moving from (S>0) can't reach
(S<-1) in one step, and an active endpoint at (-1,0) already
has an incident old edge. If the endpoint is inactive it cannot
be a source either. A source from (S>0) offers edge endpoint
heights summing to at least zero, since they differ by at most 2.
The original source's initial offers also have this property.
For any diagonal in a unit cell the crossed diagonal has the same
sum of endpoint heights. Thus old edges cannot duplicate or cross
any such proposal, except that a pre-existing incident edge at the
origin or occupied wall correctly affects eligibility. Other old
eligible tops of the full narrow initial state are permanently
blocked as shown, or acquire additional incident edges and cease
to be tips.

Put (d=X-Y) in global coordinates. A right corner vertex has
(d=h-(y-x)); reflection negates (d). For (tge1), along
any length-(t) right ancestor walk ending with a proposed or
added edge,
[
 y-x le f(t)=lfloor3(t-1)/2
floor,qquad
 y-xequivlfloor t/2
floorpmod2 .
]
The first edge is northeast or southeast and adds 0 or -2 to
(y-x). Subsequent heading types alternate axial and diagonal;
they add at most 1 and 2 respectively, with odd/even increments
by type. This proves the bound and parity, with no global-growth
assumption. The cap is strictly increasing from the first step.
The same bound for the global chart comparison holds inductively
on the candidate stage, since a proposal extends such an ancestor
walk from a root and uses the same turns.

Write (h=3q+1) or (3q+2), so (r=q+1).
For stages (1,ldots,2r-1), both charts have strictly separated
vertices: right (d>0), left (d<0). At stage (2r) they have
right (dge0), left (dle0); previous vertices were still
strictly separated. Every right candidate has a source (d>0)
and both endpoints (dge0). Its opposite diagonal, if any, has
at least one endpoint (d>0): for a northeast/southwest diagonal
the other endpoint differences are (d-1,d+1); for an
anti-diagonal the two differences are the average of the original
two. So no right candidate is duplicated or crossed by a left
one or crossed by a left old growth edge. Reflect for the other
chart. The degree and blocker tests hence make exactly the same
decisions as in the individual corners, including accepted versus
rejected proposals. Induction gives equality of edge sets as the
disjoint union of the charted additions through (2r).
This proves the enlarged window from just the one scalar snapshot
count. It also proves the eventual two-way equivalence: (r	o
infty) with (N), while choosing fixed (n=1) in the full
claim gives (a(2^j+1)=2c(1)=4) eventually.

## 3. The maximal inward frontier, with a wall reflection

The tight walk satisfies (y-x=f(t)) if and only if all relevant
increments achieve their individual maxima. The first diagonal
must be northeast and the first axial edge north (west is not
a legal turn from northeast). Every subsequent maximal diagonal
points northwest; the remaining maximal axial edges can point
north (N) or west (W). The predecessor of a tight proposal must
itself be tight at the preceding stage, by strictness of the
additive bound. At an even time (2s), (sge1), label the
possible maximal endpoints by their number (j) of west turns
among the (s) axial edges. Their coordinates and height are
[
 (2-s-j,2s-j),qquad S=s+2-2j.
]
At the next odd time (2s+1), the diagonal preserves height
and the label. Every maximal exposed endpoint has positive
height. Points on height (-1,0) when active are already
occupied, and no new edge from a tip can end below -1. The
positive-height points of this front are active
((2-s-jle 2(2s-j)) for (0le jle s)). An arriving
maximal axial edge is free because the previous front has not
reached that (y-x) projection, and axial edges do not cross.
An arriving maximal diagonal is free because its opposite
endpoints have (y-x) strictly greater than the previous cap,
and the old staircase cannot cross it by the height-sum
criterion. Same-step crossing is impossible by Section 1.
Positive-height maximal points are new; their degree is exactly
the number (one or two) of eligible parents at the preceding
step. Thus the recurrence for maximal exposed tips is precisely
Pascal mod 2 restricted to (S>0), starting at (s=1,j=0)
with height 3; a north ancestry changes height by +1 and a west
ancestry by -1. The intervening diagonal does not change it.

Let (B_s) be the set of exposed labels at time (2s), or
equivalently at the following northwest front (2s+1). Explicitly
[
 B_s=left{j:0le jleleftlfloor(s+1)/2
ight
floor,quad
  inom{s-1}{j}+inom{s-1}{j-3}equiv1pmod2
ight}.
]
Indeed the walk counting the unrestricted axial parents has
(s-1) steps starting at height 3. Reflect up to its first visit
to height zero to biject bad paths to paths from height -3 to
the given positive-height endpoint. Their number is
(inom{s-1}{j-3}); binomial coefficients outside their range
are zero. Reduction modulo 2 of the difference gives the same
answer as the parity recurrence. For (sge2), an exposed even
label (j) has incoming north if only (jin B_{s-1}), and
incoming west if only (j-1in B_{s-1}).

## 4. The two first-contact mechanisms

At (t=2r+1), consider the charted free proposals before mutual
interactions, and compare with the preceding actual snapshot
(which has the independent corner additions). All references to
free or accepted here concern the eligible post-snapshot
sources only; old remote traps remain blocked by the original
old base.

*If (h=3q+2):* previous right (dge1), left (dle-1), so the
incidence tests are unchanged. Right candidate endpoints have
(dge-1); any right diagonal in the northeast/southwest
orientation has both endpoints (dge1), hence its crossed pair
has one endpoint (dge2), impossible in the left candidate
region. If a right candidate is an anti-diagonal, its opposite
endpoints have a common (dge0) and hence neither could be a left
source. These observations also exclude crossings with existing
left edges. No right edge can duplicate an old left edge, since
its source has (dge1). A candidate offered from both sides
must go from (d=1) to (d=-1), and thus goes from
((u+1,u)) to ((u,u+1)), which is identical to its
reflection. The right sources with (d=1) are the maximal even
front; each exposed tip offers its unique northwest diagonal
and is matched by its reflection. These diagonals survive all
the filters. Therefore the only deficit is one count per
double-offered diagonal, namely (|B_r|).

*If (h=3q+1):* the right maximal even endpoints at (d=0)
are exactly on the seam and were created at time (2r).
Each is hit by an incident axial edge from (d>0) and
its reflection from (d<0), so no seam vertex can be
a source. At positive (d), the incident edge set is
unchanged relative to the isolated right chart. A candidate
from (d=1) must come from a vertex born at time (2r-1):
it is too far inward for earlier birth, and cannot be born
at (2r) since the tight clock parity makes all vertices
reached at that time have even (d). So its incoming edge
is diagonal, and its offers are axial with endpoints (dge0).
From (dge2) all offers also stay in (dge0).
Thus surviving right proposals have a source (d>0)
and endpoint (dge0); old opposition or new interactions
with the left side cannot affect them by the half-space
argument of Section 2.

The right isolated proposals from exposed seam tips have
incoming north or west, so they are one inward anti-diagonal
from (d=0) to (d=-2) and one along-seam diagonal.
These are not old edges (the preceding seam edges were
axial with a strict-side endpoint); there is no old
crossed edge because it would have a negative-(d)
endpoint above the old wall in the right chart. The
first's crossed endpoints both have (d=-1);
the second's have (d=-1,+1). They cannot be other
surviving right proposals. The second's crossing also
cannot occur among isolated proposals from (d=1)
which, as above, offer only axial edges. The dropped
proposals therefore were accepted in the isolated
model, and suppressing them does not free any surviving
candidate. Right and left surviving sets share no
edge. The inward removals are distinct, one per tip.
Along-seam duplicates within one copy arise only if
neighboring labels (j,j+1) have incoming west and
north respectively. This is exactly a `101` mask on
(j-1,j,j+1) in (B_{r-1}). If the two parents
are exposed, their indicated new even endpoints have
positive height. Hence the loss relative to two
isolated counts is (4|B_r|-2#101(B_{r-1})).

To evaluate these expressions for powers of two, the parity support
before the lower-half truncation is that of
[
 (1+X^3)(1+X)^{r-1}.
]
It is symmetric about exponent ((r+2)/2), with even coefficient
at a central integer exponent (the two binomial coefficients
are identical there). Hence (|B_r|) is half its full odd
support size. The support of ((1+X)^n) over (mathbb F_2)
is the submasks of the binary digits of (n), by multiplying
the factors (1+X^{2^i}).

For odd (k=2m+1), (r-1=2(4^m-1)/3) has (m) ones in
odd bit positions, so the submasks are even and their +3
translates odd. The odd support size is (2cdot2^m), giving
(|B_r|=2^m). For even (k=2mge4),
(r-1=(4^m-1)/3) has (m) base-four digits all 1.
A submask with digits 0,1 stays a submask after adding 3
exactly when its two lowest digits are respectively 1,0:
otherwise the lowest digit is 3 or the next becomes 2.
The submask overlap has size (2^{m-2}), so the symmetric
difference with the +3 translate has size
(2cdot2^m-2cdot2^{m-2}), and (|B_r|=3cdot2^{m-2}).
Also (r-2) is divisible by 4; (B_{r-1}) is supported
on residues 0 and 3 modulo 4, never two apart. Hence its
`101` count is zero. The loss is (4|B_r|=3cdot2^m).
Both losses are strictly positive, establishing first failure.
