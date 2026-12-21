# R74 supplement: two overlapping eight-square magic arrays from each B5 template

Same stage as the audited B5 classification on personal PR #279, not an additional full result or official proof. No changes to the two templates or prior Lean checks.

## Claim

Suppose the 16-value B5 square-additive subcase holds. In its normalized form, both five-element sides share P=(p0,p1,p2,p3) and have distinct outside labels a in A and b in B. Then there are two 3×3 magic arrays, each with eight positive square entries already in A+B. Their missing entries are 2a and 2b, respectively; the two known-entry sets share precisely the three terms of one square arithmetic progression. At least one of the two arrays has all nine entries positive and distinct, since a+b is a nonnegative square and a≠b. The ninth need not be a square. Clearing rational denominators by a common square factor gives a positive integer magic array with at least eight distinct perfect squares. The classical eight-entry question discussed in [Bremner, *On squares of squares II* (2001)](https://www.impan.pl/shop/en/publication/transaction/download/product/82367) is not resolved here; this is an implication from a subcase, not a construction.

## The two rectangles and actual coverage

In template I, a=p2+p3−p0 completes the rectangle with base p0 and adjacent labels p2,p3. Its companion b=p1+p3−p0 completes the rectangle with base p0 and adjacent labels p1,p3. The rectangles share p0,p3. In template II, a completes the same rectangle as in I, and b=p0+p1−p2 completes the rectangle with base p2 and adjacent labels p0,p1. In that case the common labels are p0,p2.

Write either rectangle as R={x,x+d,x+e,x+d+e}; its outside label is o=x+d+e. Place the nine affine values 2x+i d+j e, 0≤i,j≤2, in their 3×3 grid. Each is the sum of two labels of R; for (i,j)≠(2,2), the two summands can be chosen with at most one equal to o. Either both summands are in P or one is in P and the other is the outside label. So that value appears in the original A+B. The only missing value is 2o. For explicit coverage, the affine rows use pair sums
~~~text
x+x             x+(x+e)             (x+e)+(x+e)
(x+d)+x         (x+d)+(x+e)         o+(x+e)
(x+d)+(x+d)     o+(x+d)             o+o
~~~
Let c=2x+d+e. The permutation below is a magic square: all eight line sums are 3c. The lower-middle slot is 2o.
~~~text
c+d       c−d−e     c+e
c−d+e     c         c+d−e
c−e       c+d+e     c−d
~~~

## Distinctness and positivity

The three original labels x,x+d,x+e are distinct members of P. A coincidence between two affine entries would imply a nonzero integer relation among them with coefficients (−Δi−Δj,Δi,Δj); its positive coefficient mass is at most four, forbidden by B5. Thus all nine entries in either array are distinct.

In the formal four-label coordinates, 2a and 2b have a coefficient −2, so neither appears in P+P, a+P or b+P (each negative coefficient in those forms is at least −1). Neither equals a+b since a≠b. The same holds literally under B5: comparing 2a with P+P has positive coefficient mass at most four; with a+p it reduces to a−p; with b+p it has mass at most five; and with a+b it reduces to a−b. Same for 2b. The verifier also directly compares both symbolic eight-entry supports and verifies that their intersection is the three pair sums of the two common labels; all equalities among actual cells are preserved by the already-proved B5 transfer.

Any zero among the eight known square values is impossible. If it is in an affine corner, at least one of the two affine grid lines outward from that corner includes no missing vertex. Zero is at that line's end. If it is at an affine side midpoint, the line through the center to the opposite midpoint includes no missing vertex and again has zero at its end. In either case the two other distinct nonnegative squares on a 3-term arithmetic progression starting at zero would be t and 2t, impossible because sqrt 2 is irrational. The affine center cannot be zero because both opposed midpoint values along a nonzero step are present and one would be negative. All eight known squares are therefore positive. Since a+b≥0 and a≠b, at least one of 2a,2b is positive, completing the desired all-positive array (its ninth is not proved square).

## Verification boundary

`verify.py` computes the two templates as exact integer vectors, checks 16 total support values, the eight actually covered cells per rectangle, the exact location of each missing double, the B5 coefficient bounds, every magic line, and the common 3-entry AP. `EightBridge.lean` checks the covering identities, all eight line sums and positivity of one of the two doubled outsiders after clearing denominators. The nonzero proof and B5 transfer are paper. Nothing here establishes either the existence or impossibility of a 16-value square-additive grid under B5, let alone H1.
