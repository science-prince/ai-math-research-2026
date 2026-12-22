# The wide D-toothpick roof, exact two-corner window, and eight-edge contact loss

Original queue #69, [OEIS A194696](https://oeis.org/A194696), with wide increments
[A194441](https://oeis.org/A194441) and corner increments
[A194693](https://oeis.org/A194693). Here is a precise result for the
source-clipped grid process below. All geometry and the combinatorial
identification of its frontier are paper proofs. The supporting roof
arithmetic and dyadic Pascal calculation have strict Lean proofs; no
universal offset-one claim or official solution is made.

Let N=2h, with h a power of two and h>=4. At stage N the wide
structure has a literal zigzag roof. Subsequent births split exactly
into disjoint lower and exterior processes. **Unconditionally**:

* For offsets 1 through h+1, the exterior birth set is the disjoint
  union of the two translated/reflected isolated corner birth sets.
* At offset h+2 its first discrepancy is exactly eight missing edges,
  with their locations given below. There are no extra exterior edges
  at this offset.
* Any additional births through the window are below the roof. If
  the total offset-one count is 4, then the lower process is already
  extinct and hence these statements are about the total counts too.

Consequently the source pointwise eventual identity is equivalent to
the scalar assertion that the wide count at N+1 is 4 for all sufficiently
large dyadic N. The scalar assertion remains unproved here. This is not
a proof of the count at all dyadic stages; in particular an exterior
deficit does not imply a total deficit if a lower component is active.

## 1. The rule and reproducibility boundary

A grid edge is a unit axial segment or the diagonal of a unit cell.
From every vertex of degree one, with incoming direction from its
unique neighbor, offer the two unit grid directions turning by 45
degrees from that heading. Old duplicates and opposite diagonals of
the same cell are excluded. If two free proposals cross inside a
cell, discard both; equal undirected proposals count just once.
New edges may meet old vertices. Initial objects are present before
updates, as specified below.

For the wide model, the stage-1 seed is (0,0)--(0,1). A source is
eligible only if 2|x|<=y and it is not (0,0); its target can be
outside that wedge, but an outside target cannot grow. This is the
source-clipped operator occurring in the pending [#289540](https://github.com/lefttosolve2/open-math-agents/pull/289540)
statement (not that statement's tautological target). For a right
corner, preplace the infinite zigzag from (0,0) leftwards, whose
vertex of first coordinate x<=0 has height -(x mod 2).
The active condition is 2x<=y. The original exposed root (0,0)
has incoming northeast, so the first two edges go north and east.
The left corner is its reflection. The infinite zigzag causes no
infinite computation: in t steps all new endpoints have both
coordinates of absolute value <=t, and at most the local t+1
initial teeth affect them. Any simulation truncation must keep a
distant artificial loose endpoint inactive.

This reading matches every published term in the displayed
A194440/A194441 and A194692/A194693 tables tested by the replay.
[#227427](https://github.com/lefttosolve2/open-math-agents/pull/227427)
also reconstructs the picture using an enlarged *target*-clipped
wedge and newest oriented arrivals. Its wide literal birth sets match
the same 96 checked transitions. These are syntactically different
rules; the theorem here is for the source-clipped operator throughout.
No general equivalence of the two rule formulations is assumed.

### Fresh-tip and parity law

Every free edge after the first update comes from a vertex born
in the preceding stage. Indeed, if a degree-one vertex already
existed before that stage, it also had the same unique neighbor
then. A free proposal from it was free before (blockers are never
removed), and if all preceding free proposals were accepted,
it would already be present. The eligible region is fixed.

At each stage all born edges have the same type (axial or diagonal),
and all newly born vertices have one common checkerboard parity
x+y modulo 2. This follows inductively from the fresh-tip property,
since turns switch type, axial edges flip parity and diagonal edges
preserve it. The two diagonals of a cell have different endpoint
parities, so a diagonal stage's free proposals do not cross one
another; axial stages have no crossings either. This completes
the joint induction (wide first update: two diagonals from the
top of the seed; corner first update: two axial edges from its root).
In particular every newly reached vertex has one or more actual
parents at its birth and no old incident edges.

## 2. The unconditional dyadic roof

The maximum available y at stage n is n, because the seed and
every subsequent unit step increase y by at most one. A new point
on y=n must come from maximal height at stage n-1; a maximal axial
edge is north, and a maximal diagonal is northwest or northeast.
These maximal moves are free: the outer vertex is not old, and
the opposite diagonal when applicable also contains an endpoint
above the old maximum. The parity law excludes same-step crossing.
All maximal sources and targets are in the active wedge.

At even stage 2s the possible maximal heights have x equal to
-s,-s+2,...,s; at odd stage 2s-1 the x values are
-(s-1),-(s-1)+2,...,s-1. The exposed-tip indices on the odd
stage are Pascal row s-1 modulo 2. The axial step copies the
previous exposed indices, and at each diagonal step two different
parents arriving at one new point give degree two, so the
exposed index is the xor of the adjacent previous indices. This
gives the row by induction, with row zero the unique seed tip.
When s=h is a power of two, row h-1 is all ones (over F2,
(1+X)^(h-1) = 1+X+...+X^(h-1)). Thus all h maximal odd-stage
tips emit both upward diagonals at N=2h. These are exactly the
zigzag edges joining consecutive vertices

    roof vertex at x: (x, N - (x mod 2)),  -h<=x<=h.

No other vertices lie on the top two rows. To verify this last
point, there are no y>=N-1 vertices before stage N-1, and the
newborn parity at N-1 and N is h modulo 2, hence even. Thus the
only possible sites at y=N are even x, and those at y=N-1 are odd
x. All old vertices have |x|<=h: before stage N a source has
2|x|<=y<=N-1, hence |x|<=h-1, and targets add at most 1.
Every such permitted site at these two heights is already on the
displayed zigzag. All roof vertices other than the two endpoints
have degree at least two. At right endpoint R=(h,N) the unique
incoming edge is northeast, from (h-1,N-1); at left endpoint L
the same holds by reflection.

## 3. Why the lower process cannot influence the exterior

Temporarily extend the roof-height formula to all integer x:
H(x)=N-(x mod 2). A nonroof site is strict lower if y<H(x) and
strict upper if y>H(x). Every old vertex off the roof is lower.
An edge from strict lower to strict upper requires x even,
target x odd, y=N-1 and target height N. Its opposite diagonal
joins the two roof points of that cell. Every potential crossing
of this kind lies in the physical roof range: an active lower
source has |x|<=h-1, and an active upper source going down to a
strict lower point must have y<=N, hence |x|<=h-1 because
at |x|=h the roof height is N and h is even. Since each step
changes x by at most one, both x coordinates are in [-h,h].
The attempted crossing is therefore blocked, whichever side
offers it. The only vertices with equality y=H(x) outside that
range are inactive (their height is <=N but |x|>h).

An eligible lower source cannot touch R or L either. In the
right case lower source y is at most N-1 and within one row, so
y=N-1. The active wedge rules out x=h,h+1, and x=h-1 would be
a roof vertex, not lower. The left case is identical. Thus
the first exterior moves from R and L cannot be obstructed by a
lower birth or loss of the root tip. The two endpoint-to-exterior
edges per root are axial, not old, and the root then has no
exposed status. All remaining roof vertices were already
non-exposed. Hitting a roof vertex gives no new tip.

All subsequent upper candidates come from active upper sites;
all lower candidates come from active lower sites. They can
share roof endpoints but not an edge or crossing. For a
direct algebraic check, crossings can happen only between the
two diagonals of a unit cell. A cell cut by the physical
zigzag has its crossing diagonal blocked already; other cells'
diagonals are wholly on one strict side except possibly a
roof endpoint. Outside the roof range, lower candidates cannot
reach past its end because active lower sites satisfy
|x|<=h-1. Thus the upper and lower processes are independent:
neither affects the occupied off-roof sites, degrees, duplicate
test, or crossing test used by the other. In particular, the
exterior part has exactly four births at N+1, the two branches
from each root. If the total is four there are no lower births
at N+1; then no new lower tip can exist for N+2, and so it stays
extinct. More generally all lower edges lie in the finite
rectangle [-h,h] by [-1,N]; the first stage with zero lower
births kills this lower component forever. Thus it must die
in finite time, but this gives no sharp extinction at N+1.

## 4. Two independent corners before contact

In a right translated chart write (x,y) for position relative
to R=(h,N); the left chart is its reflection. Except for its
first move, every step moves x by at least -1; the first move
is north or east and cannot decrease x. A right ancestor walk
of length t therefore has global x>=h+1-t. The bound is strict
positive until t=h+1, at which time seam x=0 is possible; the
left copy gives x<=0. During these stages the right sources
lie in global x>0, so their active source inequality is exactly
2x<=y in the right chart. The translated base zigzag agrees
with the isolated corner in the reachable strip: its x extends
left from R across length 2h, and through t=h+2 only depth
h+1 is needed. Interior edges cannot interfere by Section 3.

Before and at t=h+1, right proposed edges have a strict
positive source and nonnegative target, and the mirror left
ones have a strict negative source and nonpositive target.
Hence no duplicate edge is shared. An opposite diagonal has
the same x-coordinate interval as its original diagonal, so a
right diagonal cannot cross a left proposal or old growth edge
in these halfplanes. Both copies see the same decisions as in
isolation, with the same initial roof. This proves exact
birth sets through h+1 by induction.

## 5. Exactly two exposed seam tips

For a right corner, at t>=2 the maximal inward x=1-t forces
the first move north, then a northwest diagonal, followed
by west axial edges alternating with northwest or southwest
diagonals. For t=2s even, label the point by j, the number of
southwest choices among the s diagonals. Its relative height
is s+1-2j and it is at x=1-2s. At t=2s+1 an axial west step
copies that label and height to x=-2s. Interior and upper
constraints on this front reduce exactly to positive height.
Indeed a max-inward arriving point of positive height is new
by the x bound, and the crossed diagonal of any arriving
inward diagonal would have a vertex further left than the
previous maximum, so the edge is free. The wall does not
obstruct these positive-height edges (a crossed edge reaching
positive height cannot be a roof edge). At the even clock
a height-zero arrival, when possible, has odd x and can be
born, but its following west step reaches even x, y=0, already
occupied by the roof, so it cannot propagate on the maximal
front. Its nonwest axial offer cannot attain the next inward
bound. Arrivals below zero cannot propagate, because positive
height only decreases by one per diagonal and old roof
vertices are not exposed. The maximal exposed odd-clock
front therefore obeys Pascal xor with absorbing wall at
height zero, starting height 2 at s=1.

There is a standard ballot reflection counting the parity:
at parameter s an exposed label j must have 2j<=s, and the
number modulo 2 is

    binom(s-1,j) + binom(s-1,j-2) modulo 2.

Here negative binomial indices are zero. To see it directly,
after the first fixed up step the remaining walk has s-1
up/down steps and starts at height 2. Reflect the bad walks
up to their first height-zero hit; this replaces start 2 by
-2 and removes two down steps from the standardized count.
Subtracting bad paths equals addition modulo 2. The exact
parity propagation needs only that each new site exposed
condition is xor of at most two distinct parents, since both
arrivals into positive height are free.

At the seam t=h+1, put s=h/2, a power of two at least 2.
Row s-1 is all odd; subtracting its translate by two and
restricting to 2j<=s leaves only j=0,1. Thus the two exposed
tips are at relative heights s+1,s-1. Their parents at the
preceding diagonal clock have respectively northwest and
southwest incoming headings: at parameter s-1 the top label
at height s is exposed, whereas the next candidate at height
s-2 is not (binom(s-2,1) is even, and zero height is excluded
when s=2). Hence both diagonal predecessors derive from the
top exposed point of the odd axial front at time h-1.

## 6. Why the first exterior difference is exactly eight

At t=h+1 each seam vertex reached from one side is also hit
by its mirror from the other side and has degree at least two
in the joined process. The right seam tips at relative heights
s+1 and s-1 would each offer two westward diagonals in isolation
towards x=-1 (global first coordinate). Their left mirrors
would each offer two eastward diagonals to x=1. These eight
edges are distinct. They were all free in the isolated
process: the seam tips are fresh and the opposite diagonal
has one endpoint beyond the previous same-side domain.

It is necessary to check no omitted edge could instead be
offered from its strict-side target in the actual joined
process. For clarity consider a left isolated seam proposal
into the right side. Its possible target heights at global
x=1 are N+s-2, N+s, N+s+2. At the two outer heights the right
corner has just offered an axial vertical edge from its fresh
diagonal parent of a seam tip, pointing away from that seam
tip's height. This edge is free (fresh source, no axial
crossings). If the target is an exposed tip it has only that
one incoming edge and cannot turn back upwards/downwards
towards the seam tip it moved away from. If it has two
incident edges it cannot offer anything. At the middle
height N+s there is no fresh arriving edge at that time:
the only possible westward parent at x=2, height N+s was
already born at time h-1, and is too old to offer at h+1.
The only vertical parents on x=1 at time h are the two
exposed diagonal parents of the seam tips, both of which
offer vertically outward, not to the middle. Eastward
arrivals to x=1 would need a source on seam at time h,
which is still unreachable. This proves no opposite-side
replacement for the omitted eight edges.

The remaining right proposals have source x>=1, target
x>=0; the left proposals are reflected. Their degree tests
are unchanged at strict-side sites, and the same halfspace
argument as in Section 4 excludes cross-side crossings,
including with existing growth edges. No omitted seam
proposal having an opposite diagonal could free any
surviving proposal, because the hypothetical seam proposals
have the same checkerboard parity as all candidates in that
diagonal stage. All eight omitted edges and only those
are missing. Up to this stage the isolated union itself is
disjoint: through h+1 by halfspace; at h+2 any potential
overlap of the seam-offered edges with a strict-side offer
was excluded, and two opposing seam offers end on opposite
sides. This yields both the literal missing edge set and the
eight-count exterior deficit.

## 7. Relation to the source and previous work

For each fixed offset t, h+1 eventually exceeds t. If the
wide offset-one value is eventually four then the lower
component is absent at each sufficiently large dyadic stage;
the exact window proves the pointwise stabilization. The
converse takes t=1 because the isolated corner has two first
births. The as-yet-unproved dyadic offset-one assertion is
therefore the precise remaining scalar obstruction for this
source-clipped model. All simulated dyadic trials additionally
had no lower births at the tested offsets.

The earlier Wider #69 stage analyzed fixed-window stability
and boundary columns in a reconstructed wedge. The new claims
here are the top-roof barrier independent of any interior
on/off assumption, its linear exact window, and its constant
eight-edge sharp exterior loss with a proof excluding reverse
offers. No priority claim across all literature. Related narrow
two-snapshot transfer [#327004](https://github.com/lefttosolve2/open-math-agents/pull/327004),
narrow sharp-contact work in this research queue, and the
Pascal/age approach in [#263293](https://github.com/lefttosolve2/open-math-agents/pull/263293)
are credited. Narrow geometry, seam timings and parity differ.

The Lean auxiliary module proves exact forbidden roof-crossing
arithmetic in both orientations, wedge coverage, root isolation,
two-side separation, the signed inward bound and the two
dyadic Pascal-front facts. It does not model the full growing
edge sets or prove the ballot reflection bridge, so it is not
an end-to-end official compilation. The replay separately
checks the literal geometry, seam edge differences, parity
fronts, multiple rules and source terms. It is finite evidence,
not a substitute for the proofs above.
