# Limits of round symmetries in the 35- and 48-player Social Golfer problems

Scope: a pair-unique round is a partition of the players into equally sized groups;
an unordered pair can occur together in at most one round. A player automorphism
permutes the round partitions. We analyze eight rounds for 35 players in groups
of five, and nine rounds for 48 players in groups of six. Both schedules would
leave exactly two other players un-met by each player.

## Claims and verification boundary

1. No 35-player eight-round schedule has a player automorphism which cycles
   all rounds, or a group of order eight acting regularly on rounds.
2. A separate 35-player symmetry type, seven rounds cyclically developed by
   one permutation with the eighth round fixed, is also impossible.
3. No 48-player nine-round schedule has a group of player automorphisms
   transitive on rounds. In particular no player permutation cycles all nine
   rounds.
4. Given an affine plane of order q >= 5, delete one point. In each of all q+1
   parallel classes, retain the q-1 remaining points of the line through the
   puncture, move exactly one point from each other, full line, and put the
   moved q-1 points together. If this forms a pair-unique q+1-round schedule
   on q²-1 players, no additional round in groups of q-1 is possible.

These are not unrestricted nonexistence results, not a proof of the original
Social Golfer problem, and not a registered Left to Solve proof. The group and
incidence reductions below are paper mathematics. In claim 1 the final
exhaustive incidence rejection and a completeness bridge for the row
enumerator are Lean kernel-checked. For claims 2 and 3 the finite searches are
independently replayed in two implementations, not verified in Lean. Lean
checks supporting arithmetic, including the counting inequality in claim 4.
The previous affine-start bounds (personal PR #343) are separate. This
package makes no unverified priority claim, nor does it treat results on the
25-player subcase as results on 35 or 48. The exact official target has not
been fetched or compared in this offline window.

## 1. Reduction from permutation order and saturation

If a permutation induces a single cycle of length p^a on the rounds, raise
it to the prime-to-p part of its order. Its order is now a p-power and it
still cycles the rounds. All its player cycles have p-power length, so its
order is its largest player-cycle length. The permitted orders are therefore
8, 16, 32 for 35 players and 9, 27 for 48.

Let τ be the eighth or ninth power, respectively. It fixes each round as a
partition. If a group moves under τ, it consists entirely of players moved
by τ, since otherwise the fixed player would appear in two groups of that
same round. If a group is fixed, it includes the whole τ-orbit of every
member. Within one long player cycle of length pk, where p=2 or 3 and
k is the number of rounds, at most one of its full τ-orbits can be together
in a group of the base round. Indeed σ sends these τ-orbits to one another,
and sends the base round to distinct rounds before revisiting that orbit.
Two together in the base round would force a common pair to occur twice.
The same reasoning holds for player cycles of length 4k, p=2.

* Order 16 (35 players): there are one or two 16-cycles. The blocks that
  move in the base round come in pairs, and consume a multiple of 10 long
  players. The fixed blocks use at most two long players per 16-cycle from
  the preceding observation. With one cycle this requires 14 or 16 moved
  players in moving blocks, impossible. With two it forces exactly 30 in
  six moving blocks, leaving all three short players in the sole fixed
  block. A pair of short players has an orbit shorter than eight and cannot
  occur in the base round, a contradiction.
* Order 32 (35 players): there is one 32-cycle. A 2-cycle of groups under τ
  would put a fixed-point-free involution τ² on a set of odd size five,
  impossible. Thus moving groups come in fours and consume at most 20 long
  players. But at most four long players can be together in any τ-fixed
  groups in total, a contradiction.
* Order 27 (48 players): there is one 27-cycle. Moving groups come in triples.
  They would consume a multiple of 18 among these 27 players, hence at most
  18. But at most three of that cycle can be in τ-fixed groups, a
  contradiction.

For the remaining cyclic orders 8 and 9, two players in short cycles
cannot meet: their pair returns to itself before the base round does.
There is at least one short player since the population is not divisible
by the number of rounds. Each of them needs all 32 or 45 of its opponents
to be long, so there are exactly four long cycles and three short players
for 35, or five long cycles and three short players for 48. Each short
player meets every long player, and no other short player. Thus each
ordinary group has no short player and the three special groups each
contain one. A player on a long cycle also misses exactly two long players.

## 2. The 35-player incidence obstruction

A color means a long orbit. In a base week, write r_g for the number of
players of a color in group g. Each of four color rows sums to eight.
The column capacities for long players are (4,4,4,5,5,5,5). Any pair of
opposite elements in a color has orbit only four, so is forbidden.
All other same-color pair types are the three unsigned cyclic distances
1, 2, 3, each meeting two partners per player if used. If any such type
is omitted, the two missing neighbors plus the missing opposite neighbor
would exceed the budget two. Hence m(r)=Σ_g binomial(r_g,2)=3. In particular
every entry is at most three. If all three short players are fixed, each
of their groups contains exactly one of each color. If they act as 2+1,
place the fixed short in column 0: every color row has first coordinate
one and next two summing to two. In either case every row sums to five
over the last four columns.

For two distinct color rows a,b, the dot product counts base pairs between
their colors. Each pair orbit has eight distinct pairs and the different
pair orbits exhaust the complete bipartite color pair. Thus a dot product
is at most eight. Each color meets 29 long players per person, of which
six are same-color partners. Its three off-diagonal dots sum to 23, so
each dot is seven or eight. This gives exactly the Lean profile constraints.
The four ordinary entries are exhaustively enumerated by their four base-4
digits with sum five; their heads are the patterns above. There are
12 and 36 rows respectively, with no four-row matrix satisfying all
capacities and dots. The Lean search selects three rows and obtains the
only possible fourth by subtracting their column sums from capacity.
It uses kernel `decide`, not `native_decide`. The independently
implemented exact profile search agrees.

The same argument extends to any order-eight player group with regular
round action. Every involution fixes at most three players, since any
pair of players it fixes cannot have met in any round. If there are at
least three involutions, a regular player orbit is impossible, since
every player in such an orbit would miss each distinct partner obtained
by applying an involution to it (the pair would be stabilized). Without
a regular player orbit, every player stabilizer has even size and contains
an involution; at most seven involutions can then cover at most 7×3=21
players. In the other case there is exactly one involution (the number
of nonidentity involutions is odd, since non-involutions pair with
inverses); it lies in every nontrivial stabilizer. Two short players
cannot meet again; there are exactly four regular player orbits and
three short players. The short partitions are unchanged, because their
orbit sizes are powers of two. Regular-orbit pairs come in one forbidden
involutive type and three non-involutive inverse pairs of relative
elements, each with eight members and two partners per player. Cross-color
pairs have eight-element orbits. Thus the same Lean-excluded color
profiles apply without assuming the group is commutative.

## 3. Seven developed rounds and one fixed (35 players)

Take the prime-to-seven power; since 49>35 the player action has order
seven. On the seven groups of the fixed week, the permutation must act
as a seven-cycle: if it fixed every group, the group size five could
not accommodate any player seven-cycle. Now it has no fixed players, so
there are five player seven-cycles. A representative fixed-week group
must contain one of every color. If it contained two from the same
color, a nontrivial translate would intersect it, contradicting the
partition. Choose the residue 0 in each color at that representative
group. The fixed week reserves difference zero in every inter-color
pair.

In a base developed week there are five rows of sum seven, seven columns
of sum five, and m(r)=2 or 3 by the budget of two missed players. There
are at most six inter-color orbits available after the fixed week.
A color with m=2 has no missed partners outside its color and so its
dot with every other color is six. If m=3, each dot is at least four.
These relaxed necessary constraints produce exactly 906 normalized
profiles. For each, the exact residue CSP rejects all assignments
with zero difference reserved. See section 5.

## 4. 48 players: reduction from transitivity and all rank-two branches

Suppose the player-automorphism group is transitive on nine weeks.
Choose its Sylow 3 subgroup P to contain a Sylow 3 subgroup of the
stabilizer of one week. The intersection P with that stabilizer is
therefore a Sylow 3 subgroup of the stabilizer. The orbit of that week
under P has size nine, by taking the 3-part of the full orbit–stabilizer
identity. The action of P on weeks is faithful. Otherwise a nonidentity
element of order three in its kernel fixes the nine partitions.
Any fixed player must meet every moved triple: if it meets one, the
group is fixed and contains the triple; if not, it misses three players
instead of at most two. Each moved triple can appear in a fixed group
in only one week and can meet at most three fixed players there, so
there are at most three fixed players and M>=45 moving players. Every
week, at most six of eight groups move (they come in triples), so at
least M−36 moved players appear in fixed groups. Each can do this in
at most one week. Thus 9(M−36)≤M, impossible. This proves kernel
triviality for the 3-group, not necessarily for every automorphism.

If P has a week permutation of order nine, it cycles all weeks. We
already ruled out player order 27; player order nine is treated below.
Otherwise the week action of P has exponent three. Choose a nonidentity
central z of P. It cannot fix a week, as centrality and transitivity
would make it fix every week. Its three orbits of length three are
blocks, and P induces a transitive 3-group on them. An element g
cycling those blocks has order three. Since g commutes with z and
g is not in <z>, their subgroup is C3×C3 and acts regularly on the
weeks.

For this regular rank-two group, a player orbit has size 9, 3 or 1.
For each order-three subgroup L, at most three players are fixed by
L. A pair of them cannot meet since it has a nontrivial stabilizer,
and any player misses only two others. A 3-point orbit uses all
three of the allowed fixed points for its stabilizer line, so
distinct short orbits have distinct lines. There can be no globally
fixed player if a size-three orbit exists. Therefore there are
exactly the following configurations: five long orbits and three
globally fixed points; five long orbits and one size-three orbit;
or four long and four size-three orbits, with all four stabilizer
lines represented.

### Five long orbits (cyclic or rank-two)

The long-color capacities are (5,5,5,6,6,6,6,6). As in section 2 the
three short players cannot meet one another and meet every long
player. Hence each long row has three entries in the first three
columns in total and six in the ordinary columns. If the shorts
are fixed, each short column has one of each color. If the shorts
are cycled, write them as s mod 3. Each long color has three
appearances in total in the special groups, and the phase differences
χ(x)−s of those positions must cover all three classes of Z/3.
Here χ is residue modulo 3 under the cyclic action, or the quotient
by the short orbit's stabilizer line under C3×C3. This condition is
exactly what makes all long-short pair orbits distinct. For each
long color, m(r)=3 or 4 since there are four unordered nontrivial
difference classes and each missing class removes two partners.
Each inter-color dot is at most nine and at least seven. If
either row has m=3, its two missed long partners are already in
its own color, so the dot must be nine. These constraints generate
10 normalized profiles with fixed shorts, 225 with cycled shorts.
Both the cyclic and the C3×C3 residue CSPs reject all profiles.

### Four long orbits and four short orbits (only rank-two)

Each short class must meet all players not in its own 3-point orbit;
this already uses all 45 required opponents. It occupies three
distinct columns, no two of its players in the same group. For two
distinct short classes, the action on their nine relative pairs is
regular, because the stabilizer lines intersect trivially. They
must share exactly one column. Therefore the four labels short
incidences have each label of degree three and each pair of labels
in exactly one column. A column with all four labels would leave
eight singleton appearances in seven available columns, impossible.
Two triple columns would repeat a pair on four labels. If no triple
appears, the six pair columns are the six edges of K4, with two
empty columns. If one triple appears, there are three pair columns
joining the fourth label to each member of the triple, three
singleton columns of the triple labels, and one empty column.
The rank-two group acts on its four lines by all permutations:
GL(2,3) has size 48 and the kernel of its action on lines consists
of the two nonzero scalar matrices, since preserving the two axis
lines and their diagonal forces a scalar. Thus either short
incidence can be relabeled as the two shapes in the programs.

For every short label and long color, the sum of that long color's
occupations over the three columns of the short label is exactly
three, one representative for each distinct long-short pair
orbit. The long-color row sum is nine, m(r) is three or four, and
the long inter-color dot restrictions are unchanged since long
players' only missing partners are long. There are four matrices
for the first shape and two for the second, verified by direct
exhaustive products as well as residual-capacity DFS. Normalize
the first occurrence of each short class to zero by shifting its
quotient labels, leaving two possible assignments for the other
two positions. The independently checked residue CSP covers all
six matrices and 16 assignments of short labels per matrix
(96 in all). It rejects each branch. In this check use the four
kernel maps χ = x, y, x+y, x+2y; require three distinct phase
differences χ(x)−s for every long-short class pair.

## 5. Exhaustive finite-check details and replay

For the round-symmetry arguments, label a long
orbit as the translation group G itself: Z/7, Z/9, or (Z/3)². In one base
week, a choice for a long color is a partition of its residues into
set-sized groups according to its row profile. Within one color the
unordered types are nonzero differences modulo sign, each used
at most once. Between two colors, each oriented difference may be
used at most once across all their coinciding groups. In section 3,
difference zero is reserved by the fixed week. With short orbits,
enforce the phase constraints from section 4. These are necessary
because equal differences (or opposite differences in the same
color) are precisely the pairs sharing a translation orbit.

Finite normalizations: permute color names and choose a color with
lexicographically largest possible row after independently sorting
its special and ordinary columns. Sort those column blocks for
this row, and sort the remaining color rows lexicographically
nonincreasing. The list implementation permits multiple equivalent
profiles; the counts are not symmetry-orbit counts. Ordinary columns
have arbitrary names. With one moving short class, all special
column permutations are affine transformations s↦us+t mod 3;
the multiplier u lifts to a common automorphism of the long group
and t is a choice of short origin. These changes preserve phase
distinctness. In the four-short branch the column order comes from
the shape and the four long rows are sorted. In the shape with two
empty columns, they can freely swap; the production code chooses
a largest first row with first coordinate at least its second.
This misses no profile, and the independent script checks without
this assumption.

Long residues can be independently shifted within every color only
if there is no fixed-week difference reservation. Each shift changes
all relevant differences by a uniform offset for a pair of colors,
and all short phases by a constant for each long-short pair. In the
seven-developed case the fixed-week choice defines zero in every
color, so only a common shift can be used after that. The
production and independent solvers use different occupied-group
anchors for zero; the common group automorphisms used by the cyclic
production code are valid global symmetries (multiplication by a
unit, and swapping two otherwise equal fixed-short columns).

Production profile computation enumerates row vectors with bounded
entries, using either fixed patterns or base-four digits, and
backtracks on residual group capacity and all pairwise rejections.
`replay_profiles.py` instead generates bounded compositions and
intersects literal compatibility sets, verifying identical profile
sets rather than merely counts. Production cyclic solvers generate
residue partitions by multiset permutations and use explicit modular
difference masks. Independent implementations use disjoint group-mask
filling and shifted intersection cardinalities, with different anchors
and branch tie breaks. The five-long rank-two branches reproduce
the exclusions in both the multiset-permutation difference-mask
programs `rank2_fixed.cpp` and `rank2_short3.cpp` and the translated-
mask implementation `replay_regular_rank2.cpp`. The four-short
branch compares C++ translated masks against a separate Python
implementation based on explicit group-relative differences and
a last-occurrence normalization for short labels. Total exhaustion
counts are in the included logs.

Casual unrestricted prospects: a local search with weaker C4
symmetry on 35 players got down to 7 duplicate pair-orbit excesses;
a C3 search on 48 got down to 29. These reproducible configurations
are not valid schedules; the heuristic is not an infeasibility
certificate. A copy of the low-score terminal data and the sources
is included separately from the proof logs.

## 6. Punctured affine construction obstruction

Name a point `moved` in a direction if it is moved away from its
original line to that direction's new side group. There are
(q+1)(q−1)=q²−1 total move incidences, equal to the number of
players. No side group can hold two players each moved exactly
once: they came from different parallel lines of that direction,
and their unique original line is in another direction where
neither is moved, causing two meetings. Therefore at most q+1
players are moved exactly once. If z denotes the number never
moved and o the number moved exactly once, the equal incidence
budget gives 2z+o>=q²−1. Consequently
z >= (q+1)(q−2)/2 > q+1 when q>=5. Every pair of never-moved
players has already met on its unique original line. An extra
round has only q+1 groups, which cannot keep all these players
apart. This proof does not cover omitting a direction, moving
more than one per intact line, or different adjustments after
puncturing the plane.
