# A boundary of the one-central/four-maximum rule

**Small supplement, not a new research stage or a Borsuk counterexample.**
Let the four regular anchors have edge length 19/20, and consider their
complete common unit-ball lens restricted to heights between −1/2 and 1/2.
No coloring of this entire outer enclosure into sets of diameter at most one
can use the following rule: decide a central-versus-peripheral label from
only the sorted horizontal gaps and height, and in the peripheral case use
the original index of the largest horizontal coordinate. The score deciding
the mode may be completely arbitrary, not necessarily affine.

Write A_± for the sorted gaps (0.001,0.505,0) at height ±1/4, and B_± for
(0.001,0,0.32) at height ±1/2. Their respective sorted horizontal coordinates
are (1013,1009,−1011,−1011)/4000 and (323,319,319,−961)/4000. Thus the largest
coordinate is **unique**, and every permutation of each model point also
belongs to the lens. In the lens inequality from the main note, the true
coefficient of z_1+2z_2+3z_3 is (19/20)/√8. The rational
upper bound 0.335876 exceeds it (check its square). Using that upward
rounding, the four lens left sides are 0.657601386 for A_± and
0.649737586 for B_±, each less than the required 0.6615625.

1. In each shape A_+ and A_− the reversal of all four horizontal positions
   gives two points of squared distance 511061/500000=1.022122.
   Hence both shapes must use peripheral labels.
2. Compare sorted A_+ with B_− with only its last three horizontal entries
   reversed. Both unique largest coordinates have original index 1.
   Their squared distance is 42237/40000=1.055925. Thus B_− cannot use
   peripheral labels. The height-reflected comparison forces B_+ central too.
3. Sorted B_+ and the completely reversed B_− have squared distance
   603041/500000=1.206082, contradicting their common central label.

The comparisons do not put all witness points in one diameter-one set:
indeed their distances exceed one. The result only explains the limit of
this orientation-invariant coloring template when applied to the **whole**
anchor lens, before exploiting mutual distance constraints in the actual set.

## Exact arithmetic check

Run the following Python standard-library code:

```python
from fractions import Fraction as F
L=F(19,20); U=1-3*L*L/8; c=F("0.335876")
assert 8*c*c>L*L
def coord(z):
 a,b,c=z
 return ((3*a+2*b+c)/4,(-a+2*b+c)/4,(-a-2*b+c)/4,(-a-2*b-3*c)/4)
a=(F(".001"),F(".505"),F(0)); b=(F(".001"),F(0),F(".32"))
T=[(a,F(".25")),(a,-F(".25")),(b,F(".5")),(b,-F(".5"))]
for z,t in T: 
 x=coord(z); h=sum(v*v for v in x)+t*t+c*sum((i+1)*v for i,v in enumerate(z))
 assert h<U and x[0]>x[1]; print(z,t,x,h,float(h))
def d(p,q,perm):
 a,t=p; b,u=q
 return sum((x-coord(b)[p])**2 for x,p in zip(coord(a),perm))+(t-u)**2
for a,b,perm,v in [(0,0,(3,2,1,0),"1.022122"),(0,3,(0,3,2,1),"1.055925"),(2,3,(3,2,1,0),"1.206082")]:
 z=d(T[a],T[b],perm);assert z==F(v) and z>1; print(a,b,perm,z)
```

Actual EXIT0 output:

```text
(Fraction(1, 1000), Fraction(101, 200), Fraction(0, 1)) 1/4 (Fraction(1013, 4000), Fraction(1009, 4000), Fraction(-1011, 4000), Fraction(-1011, 4000)) 328800693/500000000 0.657601386
(Fraction(1, 1000), Fraction(101, 200), Fraction(0, 1)) -1/4 (Fraction(1013, 4000), Fraction(1009, 4000), Fraction(-1011, 4000), Fraction(-1011, 4000)) 328800693/500000000 0.657601386
(Fraction(1, 1000), Fraction(0, 1), Fraction(8, 25)) 1/2 (Fraction(323, 4000), Fraction(319, 4000), Fraction(319, 4000), Fraction(-961, 4000)) 324868793/500000000 0.649737586
(Fraction(1, 1000), Fraction(0, 1), Fraction(8, 25)) -1/2 (Fraction(323, 4000), Fraction(319, 4000), Fraction(319, 4000), Fraction(-961, 4000)) 324868793/500000000 0.649737586
0 0 (3, 2, 1, 0) 511061/500000
0 3 (0, 3, 2, 1) 42237/40000
2 3 (3, 2, 1, 0) 603041/500000
```
