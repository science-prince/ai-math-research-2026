# Sharp 4×5 support and an eight-square magic array

Let A,B be increasing real sides of sizes 4 and 5, and suppose A+B is free of four distinct values in arithmetic progression and has exactly 13 distinct values. The exact enumeration of the two independent rank/frontier layouts forces A to be a translate P+c of a four-subset P of B, and B to contain a four-element additive rectangle Q. This deals with the extremal cardinality 13, not all AP4-free 4×5 sumsets. The earlier bound ≥13 applies; 13 is attained by an integer AP4-free example, but the example's sums are not all squares.

## Exact finite classification
The base recovery script exhausts one family of increasing rank maps and, separately, one family of dynamic frontiers by selecting compatible next equal-value cells. Integer covectors are exact gap-linear forms; each rational elimination is carried out without changing its row span. Rejected branches have a forced zero/incorrect strict sign or forced AP4, so the assignments of a genuine instance survive. For each of the 991 terminal branches in each traversal, VerifyRect.py checks by row-space membership that there is a unique four-subset P of B with the three gap equations producing A=P+c, and a unique four-subset Q with the crossing-sum relation q0+q3=q1+q2. The four independent relations exactly span each branch's rank-four equality space. Each traversal produces the same 25 ordered (P,Q) patterns, including five with Q=P. Numbers here count terminal representations, not distinct square-additive grids and not a claim that every pattern is square-realizable.

## The magic-array implication
Only one B label q is omitted from P. The 14 unordered B label pairs other than {q,q} therefore produce exactly the 13 distinct sums in the block. The sole counted collision cannot be a three-term-AP equality x+z=2y: its central label y must be in P and at most one endpoint is omitted, so P contains two labels at the AP's step. Shifting the B triple by those two labels forms an AP4 in the block. The unique counted collision thus arises from a four-label rectangle Q={r,r+d,r+e,r+d+e} in B, with 0<d<e and e≠2d (otherwise Q itself is an AP4). The translated pair sums Q+Q+c form nine distinct values C+id+je, with i,j in {-1,0,1} and C=2r+d+e+c. At most one of the contributing groups lacks any pair intersecting P, namely the candidate at {q,q}. Every other one occurs in A+B.

The array below, entrywise plus C, is magic (all lines sum to 3C):
```
 d       -d-e      e
 -d+e    0        d-e
 -e      d+e     -d
```
Thus if the 4×5 block consists of rational squares, at least eight of the distinct rational entries of this magic array are squares. If q∉Q or the ninth is present elsewhere in the block, it consists of nine squares. In that latter case every entry is positive: otherwise the minimum is zero and increasing steps of d from that corner would make d and 2d nonzero rational squares, impossible. With an uncovered ninth, no sign or square claim is made about it.

The previous 5×5 stripe argument shows that a primitive exactly-18-valued square-additive grid with a varying mod-2 or mod-3 square stripe has such a 13-value 4×5 majority core (transpose as needed). This yields a conditional eight-square bridge, not a nine-square construction, classification of all stripe-free cases, or full H1 solution.

## Run
```sh
RECT_VERIFY_SOURCE="$PWD/prior_R16.py" python3 -B VerifyRect.py
sha256sum -c SHA256SUMS
```
Exact Python enumeration and paper implications only, not a Lean kernel proof of the classification or official OMA proof.
