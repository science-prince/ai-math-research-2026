# Prime-order symmetries of a hypothetical S(6,9,45)
Stage result for mse-263131. Necessary profiles (order, number of fixed points):
(2,1), (2,3), (3,0), (3,3), (5,0), (11,1), (41,4), (43,2).
Neither existence of the design nor realizability of any listed profile is claimed. This is an additional restriction, independent of our earlier fixed-child fractional exercise. The order-7 argument overlaps with our earlier work and is included for completeness, not counted as a new result.

## Derivation
Count fixed six-subsets by their unique containing block, which must be invariant. Write f for the fixed-point count, m=(45-f)/p for the number of moved cycles, and x_i for the number of invariant blocks made from i whole moved cycles and 9-pi fixed points. Use C(n,k)=0 for k>n. For p=2 the four counts are
```
84x0+7x1=C(f,6)
35x1+10x2=m C(f,4)
10x2+9x3=C(m,2) C(f,2)
x3+4x4=C(m,3).
```
For p=3 they are
```
84x0+x1=C(f,6)
20x1+2x2=m C(f,3)
x2+3x3=C(m,2).
```
For p=2 any block with >=6 fixed points is invariant, so fixed intersections >=6 have size 7 or 9. If N_j counts all blocks meeting the fixed points in j points, the incidence sums at levels 4 and 5 are 82 C(f,4) and 10 C(f,5). Taking their first-minus-five-times-second difference eliminates N5 and yields N4−70x1−504x0. The first fixed-subset equation thus gives N4=82 C(f,4)−50 C(f,5)+10 C(f,6)−336x0>=0.

For p=2 or 3 and f>=42 there is just one moved cycle. A noninvariant block and its image share at least 9−p>=6 fixed points, impossible. If all blocks are invariant, blocks through four fixed points and one moving point necessarily contain a second moving point; the two incidence counts would be 10 and 1. The exact forward and reverse enumerations now leave f=1,3,5,7 for p=2 and f=0,3 for p=3.

* p=2, f=7: A fixed six-set forces an invariant block containing all seven fixed points and one special moved pair. Take any different moved pair P. A block through P and any four fixed points must be invariant and contain exactly five fixed points: it cannot have seven, because two blocks with all seven are forbidden. The five-point intersections of these blocks through P form an S(4,5,7), impossible because the number through a fixed pair would be 10/3.
* p=2, f=5: Any moved pair and any four fixed points forces a block with all five fixed points and two moved pairs. This defines a matching on the moved pairs: there is exactly one such block through each moved pair, since two would intersect in at least six points. Choose two moved pairs not matched to one another. Blocks through them and any two fixed points must contain exactly three fixed points, never five. Their fixed triples form an S(2,3,5), whose block count would be 10/3.
* For p>=5 and f>=6, every six fixed points force an entirely fixed block, since the three remaining slots cannot contain a whole moved cycle. The fixed set would admit S(6,9,f); the standard derived-design integrality conditions at levels 0 through 5 leave only f=9 for 6<=f<=44. This f cannot occur: p would divide 45−9=36.
* For p=5, f=0 or 5. If f=5, choose a moved five-cycle. It and each fixed point determine a block with that cycle and four fixed points. These four-point sets partition the five fixed points, impossible.
* For p=7, necessarily f=3. Each pair of fixed points is in 3526 blocks, so at least five of those are fixed modulo 7. An invariant block consists of precisely two fixed points and a moved seven-cycle. The three fixed pairs would therefore require at least 15 invariant blocks; there are at most six because each moved cycle lies in at most one.
* For p>9, there are no invariant blocks, so p divides 96965=5*11*41*43 (the total number of blocks). The point cycle equation, with f<6, gives the listed profiles.

## Verification scope
The counting and the local exclusions above are paper proofs. The integer enumerator can be rerun via `python3 replay.py`; both recurrences independently give the same arithmetic list. The Lean arithmetic certificate is not a formalization of the design counting argument or the original existence problem.

## Additional necessary structure: projected S(3,4,22)
If p=2 and f=1, there are 22 moved pairs. Every union of three pairs is in its unique invariant block, which has four moved pairs and the single fixed point. Project each such block to its four pairs; this is S(3,4,22).
If p=2 and f=3, adjoin one new point * to the 21 moved pairs. Keep the same projection for blocks with four pairs; project blocks with three pairs and all three fixed points to their three pairs plus *. Three moved pairs determine their unique block, and a triple consisting of two moved pairs and * lifts to those two pairs plus any two fixed points. In the latter case the invariant block must use all three fixed points, so is independent of which two were chosen. Thus all triples have exactly one projected block. This is a reduction to a necessary quotient, not a lift or existence proof.
