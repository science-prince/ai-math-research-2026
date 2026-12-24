# Rule 210: exact eventual periods of a moving strip

This is a separate result for original queue #86, OEIS A384193. It does
not interpret the source's phrase "later" as a quantified mathematical
condition. We study a precise moving-depth recurrence and give exact
unbounded-time certificates through depth 1024. We then exclude one
specific type of persistent spatial periodicity for periods at most
1024. We do not rule out spatial period 12288 or its multiples, a finite
periodic patch, or any assertion about the stabilization of the center
at a fixed position on the infinite lattice.

## Results

For depth cap \(D\), the moving strip consists of all geometrically
possible states at depths \(0,\ldots,D\). The central slice keeps only
transverse coordinate \(z=0\) from each depth. At cap \(D=1024\):

- The entire moving strip has least eventual temporal period **8192**,
  with earliest starting time **73723**.
- The central slice's outermost 1025 bits have least joint eventual
  temporal period **2048**, with earliest starting time **4481**.
- Each of the 1024 positive-depth central bits has a nonconstant
  eventual cycle. Consequently, no positive integer \(p\le1024\)
  can serve as a persistent spatial period on any fixed-index suffix
  of the central slice reaching the moving outermost bit.
- The Pascal boundary at depth 194 still has period 512, but a single
  interior column forces that row to have period 1024. Further interior
  first doublings of the full strip occur at depths 346, 466 and 896.

Each claimed eventual time and period is exact within this finite
cap: the certificate proves a repeat for every later time, not just
for a finite sampled run. No inference is made at depths beyond 1024.

## Coordinate model and reuse boundary

We use the same coordinate convention as the earlier local
`Strip.lean` stage. Label triangles by integer triples \((x,y,z)\)
with \(s=x+y+z\) equal to 0 or 1. For \(s=0\), the three neighbours
are obtained by increasing one coordinate by 1; for \(s=1\), by
decreasing one coordinate by 1. This models the two triangle
orientations and adjacency across a side. Start the rule with only
\((0,0,0)\) live at time 0; an update flips the bit exactly when one
of its three neighbours is live.

At time \(t\), put \(d=t-x+y\). Given \(t,d,z\), the value of \(s\)
is the parity of \(t-d+z\); then \(x-y=t-d\) and \(x+y=s-z\)
give unique integer coordinates. A single neighbouring step can
increase \(x-y\) by at most 1, so depths \(d<0\) are unreachable.
Let \(A_d(t,z)\) be the bit at these coordinates. With
\(\sigma=(-1)^{t+1-d+z}\), the update from \(t\) to \(t+1\) has
same-cell predecessor \(a=A_{d-1}(t,z)\) and three inputs
\[
 b=A_d(t,z),\qquad c=A_{d-2}(t,z),\qquad e=A_{d-1}(t,z+\sigma).
\]
The \(x,y\) neighbours supply \(b,c\) in one order or the other; the
\(z\) neighbour supplies \(e\). Thus the new bit is \(a\) XOR the
indicator that exactly one of \(b,c,e\) is 1. The depth-zero row
stays equal to its initial delta at \(z=0\). By induction
\(A_d(t,z)=0\) whenever \(\lvert z\rvert>d\): the same-depth input
is zero by induction on time, and the transverse shift can reduce
\(\lvert z\rvert\) by at most one. Thus the finite strip is a closed
system when clock parity is included.

On the ray \(z=0,\ x-y\ge0\), the bit at index \(j=x-y=t-d\)
is the \(j\)th bit in the OEIS integer, counting the rightmost
binary digit as index 0. The earlier work matched the first 34
source integers; the new replay also uses literal triangle
coordinate sets independently and tests the Pascal boundary.
The previous Lean proof and its \(2^{D+1}\) period bound are
credited: we do not count either the strip coordinate recurrence,
binary Pascal boundary, or the existence of a power-of-two period
as new.

## Boolean monodromy and the exact recursion

The update can be rewritten, with Boolean AND and XOR, as
\[
 A_d(t+1,z)= (b\mathbin{\mathrm{AND}}\neg(c\mathbin{\mathrm{AND}}e))
             \mathbin{\mathrm{XOR}} a
             \mathbin{\mathrm{XOR}} c
             \mathbin{\mathrm{XOR}} e.
\]
Indeed the only cases for \(c,e\) are neither, one, or both equal
to 1. The resulting map of \(b\) is respectively identity-or-flip,
flip-or-identity, or a reset to \(a\). This formula and all
composition statements below have Lean proofs.

Write a gate as \(G(x)=u x+v\) in \(\mathbb F_2\). Its mask
\(u=0\) exactly for a reset, and composing \(G_2\) after \(G_1\)
gives mask \(u_2u_1\) and offset \(u_2v_1+v_2\). A whole
forcing block has three competing mechanisms:
1. If any gate resets, its composition is constant. After the
   first complete block, repeated applications of the same block
   produce the same endpoint.
2. If there is no reset and offsets sum to 0, the block is identity.
3. If there is no reset and offsets sum to 1, the block flips the
   state. At that site all gates are permutations, so the value
   at every time in the forcing tail flips upon shifting by one
   complete block, and agrees after two. In particular this is
   not merely a periodic bit sampled at block endpoints.

For each depth \(d\ge1\), suppose the two lower rows have exact
earliest preperiods and least eventual periods \((\tau_{d-i},P_{d-i})\)
for \(i=1,2\). Treat negative depths as the constant-zero row.
Depth 0 is also constant. All lower periods found inductively are
powers of 2. Thus their gates and clock phases repeat from
\[
 T=\max(\tau_{d-1},\tau_{d-2}),\qquad
 P=\max(2,P_{d-1},P_{d-2}).
\]
Compute the actual row from zero at time 0 through \(T+3P\)
using lower rows' saved exact words. The gates over each of the
three consecutive blocks of length \(P\) from \(T\) agree.
The composition observation gives equality of the row at
\(T+P\) and \(T+3P\). The sitewise continuation recursion then
gives equality with shift \(2P\) at every time \(t\ge T+P\).

Here and below the **least eventual period** of a finite-support
row means the least positive integer shift for which the equality
eventually holds. A length \(2P\) periodic word represents the
entire tail. Any candidate eventual period \(q\) must act as a
cyclic invariance of this word, because every phase occurs at
arbitrarily large times. The residues giving cyclic invariances
are a subgroup of the cyclic group, so the least period divides
\(2P\). Since \(2P\) is a power of two, we find the least period
\(Q\) by testing powers of two in ascending order. The earliest
valid starting time for the shift \(Q\) equals one plus the last
disagreement with that shift before \(T+P\), or zero if there
is no disagreement. Looking only at times before \(T+P\) suffices:
all comparisons later agree by the tail word. This also gives the
earliest start for any valid period. To see this, any other period
is a multiple of \(Q\) on the tail, and if it held earlier, applying
that larger shift repeatedly would transport a disagreement with
\(Q\) into the tail, a contradiction.

The same period and backward check can be done after masking any
subset of transverse coordinates, without claiming that masked
states alone determine future evolution. This gives the exact
center-column results. The joint minimal period of finitely many
periodic coordinates is the least common multiple of their exact
periods and their joint earliest start is the maximum of their
earliest starts. These reduce to maxima for the power-of-two
periods in this problem.

## Reproduction and minimality checks

The primary exact calculation uses the preceding rowwise
monodromy algorithm with a packed integer for each transverse
row. It saves just the transient and one period of the two
lower rows, with modular indexing for arbitrary later times.
The program checks one-period composition, equality at
\(T+P,T+3P\), identity/reset/flip classification, support, and
computes least periods by cyclic shifts. In particular if any
site in a forcing block flips, the whole row's least period is
\(2P\); if none does, the period divides \(P\). The table prints
every new increase of the maximum period of the entire strip and
the exact sites driving that increase.

A different exact calculation advances the **whole** strip
in time, using the three mutually exclusive minterms for "exactly
one"; it does not use the affine update or rowwise periodic
substitution. At 19 depth cutoffs it checks equality of the full
closed state with clock parity after the claimed period, inequality
after half that period when the half is even, and the last
before-start disagreement. Full-state equality at the positive
even period is an induction certificate for all subsequent times.
Half-period closure would also be valid for all phases if it
gave equality at the start, so its inequality certifies minimality
against every smaller divisor. For the lowest-period cases this
also follows from the exact row scan. The complete direct central
tape is compared across every power-of-two shift on the eventual
cycle, and before it to verify all 1025 earliest starts. A small
literal geometry simulation in triples independently checks the
coordinate recurrence's first 49 generations through depth 24.

A separate small packed recurrence in Lean checks depth cap 8
directly in the kernel. It reproduces the equality at times 17
and 49, a half-period disagreement at 17 and 33, and the
preceding disagreement at 16 and 48. The general time-parity
propagation lemma makes the period-32 equality permanent for
that Lean recurrence. The much larger \(D=1024\) computations
are exact Python, not Lean kernel computations.

The first strip-period increases after the initial Pascal ones
are noteworthy: period 1024 at 194, 2048 at 346, 4096 at 466
and 8192 at 896. In each of these four verified first increases, the unique flip is at transverse coordinate `z=d-4`; no claim is made about later increases. The Pascal bound gives period 512 on the very
edge at depth 194 (its bit is the modulo-2 binomial coefficient
at index 194); the new period-doubling occurs near the edge
but not on it. This shows why the boundary-only period is
not a universal substitute for a verified strip period. More generally,
the credited Pascal formula
\(A_d(t,d)=\binom{\lceil t/2\rceil}{d}\bmod 2\) has least positive
time period \(2^{2+\lfloor\log_2 d\rfloor}\) for each \(d>0\):
expand \((1+X)^m\) into factors \(1+X^{2^k}\) for the binary
ones of \(m=\lceil t/2\rceil\), so the coefficient is the
indicator that the ones of \(d\) are all present in \(m\).
The highest required bit has index \(\lfloor\log_2 d\rfloor\),
and flipping that bit while keeping all lower bits equal to
the corresponding lower bits of \(d\) witnesses failure
at half of the stated time period. The cyclic divisor argument
then gives the least period.

## Precisely which spatial property is excluded

Fix integer \(p>0\). A specific natural strong property is:
there exist \(B,T\) such that, for every \(t\ge T\) and every
\(B\le j\le t-p\), central slice bits at indices \(j,j+p\)
agree. Taking \(j=t-p\) for large enough \(t\) forces
\(A_p(t,0)=A_0(t,0)=1\) for all sufficiently large \(t\).
But for every \(1\le p\le1024\), the exact nonconstant cycle at
depth \(p\) supplies infinitely many times with value zero.
The same argument excludes a changing left boundary as long
as the repeated suffix includes both of these outer bits at
every sufficiently large time.

This does not preclude approximations, isolated long blocks,
or exact periodic regions away from the moving edge. It does
not test the proposed 12288 multiple and does not settle the
author's qualitative conjecture. The maximum depth and every
required time/period convention are defined in the packet.
