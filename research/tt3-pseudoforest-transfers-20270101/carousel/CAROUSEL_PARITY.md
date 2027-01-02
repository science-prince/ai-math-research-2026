# All binary obstructions to a transitive-triangle decomposition

**N087 partial research, not a proof of the Yuster conjecture.** This note
separates a classical structural theorem, its explicit packing-parity
application, and finite integral packings. Wider, 2027-01-02.

## 1. Binary criterion for every tournament

Write \(Z(T)\) for the binary cycle space of the underlying complete graph,
and \(B(T)\) for the binary span of the edge sets of its transitive triangles.
The **carousel** \(C_{2t+1}\), \(t>0\), assigns each vertex the next \(t\)
vertices as its outneighbors in a cyclic order. A substitution replaces
each quotient vertex by an arbitrary nonempty tournament, with uniform
interblock arcs according to the quotient.

* If \(T\) is not a substitution into a nontrivial carousel, \(B(T)=Z(T)\).
* Otherwise put the blocks in cyclic order
  \((R,X_1,\ldots,X_t,Y_1,\ldots,Y_t)\). Define
  \[
     \lambda(F)=\sum_{1\le j\le i\le t}|F\cap E(X_i,Y_j)|\pmod 2.
  \]
  Then \(B(T)=Z(T)\cap\ker\lambda\), of codimension one in \(Z(T)\).

In odd order there is a mod-2 obstruction to full integral coverage
**exactly** in these substitutions with
\(\sum_{j\le i}|X_i||Y_j|\) odd. More generally let \(L\) be an even-degree
proposed leave in odd order; the above parity test on \(E(T)\setminus L\)
is necessary and sufficient for **binary linear solvability**, not for
an integral packing. Equivalently in the second case,
\(\lambda(E(T))\) is the parity of the directed cycles of length three
meeting three distinct quotient blocks. To see this, sum all triangle
boundaries: each edge occurs \(n-2\) times, transitive triangles and
within-block cyclic ones evaluate to zero, and a cyclic quotient triangle
winds once around the carousel, crossing the indicated seam once.

## 2. Root-star proof and attribution

The characterization of nontrivial fundamental group of the complex of
transitive subsets as precisely carousel substitutions is **due to Burzio
and Demaria**. See their [1987 primary paper](https://dml.cz/handle/10338.dmlcz/701920),
Theorem 7 and its preceding discussion, and *On simply disconnected
tournaments*, Ars Combinatoria 24 A (1988), 149–161.
[Govc, *Computing Homotopy Types of Directed Flag Complexes*](https://arxiv.org/abs/2006.05333)
also considers the edge/triangle presentation. The following direct proof
was derived independently before identification of that prior result;
the classical topological characterization is not claimed as new.

Fix \(v\); let \(O=N^+(v)\), \(I=N^-(v)\). For a binary edge weight
annihilating all transitive triangles, add a cut weight so all edges at
\(v\) get weight zero. Only a cyclic triple with \(v\) allows its third
edge nonzero, so the possible edges are precisely \(a\to b\) with
\(a\in O,b\in I\). Form the bipartite graph \(C_v\) of these edges.
Two of its edges with a shared endpoint lie together in a transitive
triangle, and the third edge has weight zero. Thus the weight is constant
on its nonempty edge components. Discard any component having exactly one
edge in some transitive triangle; call the others **live**.

At most one component is live. Indeed, if \(a\to b\) and \(a'\to b'\)
belong to distinct live components, nonedges across the components mean
\(b\to a'\) and \(b'\to a\). For both \((a,b,a')\) and
\((a',b',a)\) to be cyclic, the \(aa'\)-edge would have to point both
ways. Conversely a live component's indicator annihilates every
transitive triangle: it meets each in zero or two edges. This gives
binary dimension zero or one modulo cuts.

Let \(X,Y\) be the row and column vertices of a live component.
For \(z\in O\setminus X\), absence of cross-component edges gives
\(Y\to z\); for every \(a\in X\), choose \(a\to b\) from the live
component. The triple \(a,b,z\) must be cyclic, forcing \(z\to a\).
The reversed argument applies to \(z\in I\setminus Y\). Thus
\(Y\to R\to X\) for \(R=V\setminus(X\cup Y)\), including \(v\).
If two rows \(a,a'\in X\) satisfy \(b\in N_C(a)\setminus N_C(a')\),
the same single-edge test forces \(a'\to a\). Therefore their
neighborhoods are nested. Group the rows with equal neighborhoods as
\(X_1,\ldots,X_t\) and write
\(\varnothing=N_0\subsetneq N_1\subsetneq\cdots\subsetneq N_t=Y\);
put \(Y_i=N_i\setminus N_{i-1}\).
The forced arcs are \(X_i\to X_j\) for \(i<j\), and \(X_i\to Y_j\)
exactly for \(j\le i\). For \(i<j\), use any \(X_i\) row and the same
single-edge argument to obtain \(Y_i\to Y_j\). These are the claimed
cyclic quotient rules.

For the converse, on the carousel quotient the proposed indicator is
the set of short clockwise arcs crossing the seam between \(X_t\) and
\(Y_1\); explicitly these are \(X_i\to Y_j\) for \(j\le i\).
A transitive triple of distinct blocks has clockwise short arc lengths
\(a,b,a+b\) with \(a+b\le t\), so the two short pieces and the
long one cross the seam the same total number of times. A triangle
meeting two blocks has two equal interblock weights. Thus the indicator
annihilates every transitive triangle and is nonzero modulo cuts (evaluate
on the cyclic triangle made from \(v\) and any live edge). Binary
orthogonality to cuts is the cycle-space criterion.

The same proof recovers the classical group interpretation: contract the
star as a maximal tree in the standard edge-loop presentation; a
transitive triangle through \(v\) kills its third edge. Orient the
remaining generators from \(O\) to \(I\). A relation has at most two
surviving edges since these are bipartite; it either identifies two
(opposite traversal signs), kills one, or is trivial. Thus the group
is free on the live components, i.e. trivial or infinite cyclic. No
topological machinery is needed in the binary packing application.

## 3. Regular and circulant refinements

In a regular substitution all blocks have the same odd size. Their
internal tournaments must be regular, and their sizes satisfy
\(s_i+2\sum_{j=1}^t s_{i+j}=|T|\) in cyclic order. Consecutive equations
give \(2s_{i+t+1}=s_i+s_{i+1}\). An index attaining the maximum forces
the one \(t\) positions before it to attain the same maximum; since
\(\gcd(t,2t+1)=1\), all are equal. The odd-total criterion in regular
tournaments is therefore precisely a carousel quotient of order
\(q\equiv3,5\pmod8\), because \(\lambda(E(T))\equiv t(t+1)/2\pmod2\).

For a circulant tournament with skew set \(S\subset\mathbb Z_n\), any
nontrivial carousel quotient is uniquely a coset quotient
\(\mathbb Z_q\), and under a unit multiplier the nonzero image of
\(S\) is the positive half-interval \(1,\ldots,(q-1)/2\). To see why,
the carousel is prime for modular decomposition: a module containing
\(i,j=i+d\), \(1\le d\le t\), must also contain their distinguisher
\(i+t+1\), which beats \(i\) at clockwise distance \(t\). Every other
vertex distinguishes a distance-\(t\) oriented pair, so the module is
the whole quotient. In a substitution any proper module meets only one
block: if it meets at least two and omits some quotient blocks, the met
labels would be a nontrivial quotient module; if it meets every block,
any omitted vertex sees it from both directions. Hence the blocks are
the canonical maximal proper modules, preserved as a partition by
translations. The block of zero is a subgroup (for every \(a\) in it,
its translate by \(a\) is the same block), and the others are the cosets.
Every carousel automorphism is a rotation: the unique outarc at each
vertex with \(t-1\) common outneighbors is its length-one arc. The
original shift by 1 induces a generating rotation on the quotient;
this gives the multiplier description. Conversely such a half-interval
quotient lifts to a carousel substitution.

Averaging over the odd cyclic translation group fixes the cocycle class
modulo cuts. The only translation-invariant cut is zero: iterate its
constant adjacent-coordinate difference round the odd cycle. Therefore
the invariant cocycle space is zero or one-dimensional. Its only
nonzero element, when present, is the pullback of odd short-distance
parity on the canonical quotient. The \(a,b,a+b\) description proves
its annihilator property directly. At prime order the nonzero case is
thus exactly a scalar copy of the carousel, and its total is odd
exactly at primes \(3,5\pmod8\).

## 4. Fully cyclic integral decompositions of carousels

For \(n\ge3\), a carousel of odd order \(n\) has a full integral TT3
decomposition invariant under all rotations **if and only if**
\(n\equiv1,7\pmod{24}\).
Counting needs \(n\equiv1,3\pmod6\). For \(n\equiv3\pmod6\), triple
orbits all have length \(n\) except the unique short orbit of
\(\{0,n/3,2n/3\}\). The size \(n(n-1)/6\) forces this orbit, but it
consists of directed cycles. For \(n=6m+1\), odd-total parity forbids
\(m\equiv2,3\pmod4\). For \(m\equiv0,1\pmod4\), the
[Skolem sequence theorem (1957)](https://doi.org/10.7146/math.scand.a-10490)
partitions \(1,\ldots,2m\) into pairs \((a_i,b_i)\) with \(b_i-a_i=i\).
The distance triples \((i,m+a_i,m+b_i)\) partition \(1,\ldots,3m\)
and their first two entries sum to the third. Translate
\(\{0,i,m+b_i\}\) for each \(i\) to obtain the covering. This is the
classical Skolem difference construction in the carousel orientation,
not a new design theorem. Non-invariant packings are not characterized
by this rotation-invariant criterion.

### An infinite separation: ordinary linear parity versus rotation invariance

Let \(n=6m+1\) with \(m\equiv2,3\pmod4\), and reverse the whole
distance-one arc class of \(C_n\). The resulting circulant \(T'\) has
**no ordinary binary obstruction**, but it has no full TT3 decomposition
invariant under all rotations. For the first statement, \(\{2,3,4\}\)
is a directed cycle inside the outneighborhood of zero, so \(T'\) is
not a carousel. A proper coset quotient into a carousel would have
order \(q\) dividing \(n\) with \(5\le q\le n/3\); the two differences
\(2\) and \(2-q\) are in the same nonzero coset but have opposite
orientations. Thus the characterization above gives no extra
binary cohomology.

For the second statement, since \(3\nmid n\), every orbit of triples
under rotations has length \(n\). An orbit in a packing must use
three distinct unoriented cyclic distances \(a<b<c\le(n-1)/2\);
otherwise a distance class is covered twice. Any such distances from
a triangle satisfy either \(a+b=c\) or \(a+b+c=n\). The latter type
cannot contain distance 1 since \(1+(n-1)/2+(n-3)/2<n\), and
all of these triangles are therefore still cyclic after the reversal.
Thus every admissible orbit has \(a+b=c\), whose sum of distances is
even. But the full range \(1,\ldots,(n-1)/2\) has odd sum. The two
linear and symmetry tests really differ on an infinite family.
At orders 13, 19 and 37 the certificate below gives ordinary full
packings for these one-distance reversals; we do not assert such
integral existence for all orders.

## 5. Exact prime-circulant certificates

The choices on \(\{d,-d\}\), \(1\le d\le(n-1)/2\), encode a skew set
by a mask; zero encodes the reverse carousel. The minimum masks
under all nonzero multipliers represent the orbits, without requiring
that they are all the abstract isomorphism classes.

| Order | Skew masks | Multiplier orbits | Exact packing size |
|---:|---:|---:|---|
| 7 | 8 | 2 | Carousel 7; Paley tournament 6 |
| 13 | 64 | 6 | Carousel 25; every other orbit 26 |
| 19 | 512 | 30 | Carousel 56; every other orbit 57 |
| 31 | 32,768 | 1,096 | All 155 |
| 37 | 262,144 | 7,286 | Carousel 221; every other orbit 222 |

For carousels at 13, 19 and 37 the odd cocycle supplies the upper bound.
A leave of size three in odd order must be a triangle; a transitive
one would extend to a full packing. In fact **every** prescribed
directed cyclic triangle is a possible leave. Cyclic triples have
all clockwise gaps at most \((n-1)/2\); their dihedral orbits are
exactly the sorted partitions of \(n\) into three such positive gaps
(reflection reverses all arcs and preserves transitivity). The
separate explicit packings for the 5, 10 and 33 types are checked.

At 7 the noncarousel orbit has \(S=\{1,2,4\}\). Its 21 affine
automorphisms with multiplier in \(S\) act freely on the 21
transitive triangles: the unique source, middle and sink of a
stabilized triangle would be fixed individually. A putative full
cover therefore can be assumed to contain \((0,1,2)\).
The pair \(04\) then forces \((0,3,4)\), and \(05\) forces
\((0,5,6)\). The pair \(25\) is left uncovered with no remaining
allowed triangle. The independent verifier checks the three forced
steps and checks six TT3 leaving either cyclic-triangle affine type.
This is an explicit example with **no binary obstruction but no
full integral covering**.

See the replay instructions and immutable receipts in this directory.
No Lean claim, all-tournament assertion, or official submission is
made. The general problem is [Yuster (2004)](https://doi.org/10.1016/j.disc.2004.07.005);
[Kabiya–Yuster (2008)](https://cris.haifa.ac.il/en/publications/packing-transitive-triples-in-a-tournament/)
gives earlier general bounds. No priority claim is made.
