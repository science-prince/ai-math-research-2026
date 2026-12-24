
# Projective packing radii for 2, 4, 6, and 8 disks; m7 initial bounds

Use the shared definitions and boundary-push lemma in the V92 paper. All enclosing radii below are for unit disks; the corresponding radii available to centers are one smaller.

For two antipodal disks, the sole radius is at least one and equality is obvious. For four, the two squared radii sum to at least four (add the two signed squared chord inequalities), so V≥sqrt(2); perpendicular equal radii sqrt(2) attain it. For six, if V<1 there cannot be an antipodal pair at all. For 1≤V<2 the safe-push threshold (V²−4)/V is nonpositive, so all three radii can be moved to V, where their adjacent projective gaps would each have to be larger than pi/3. At V=2 the regular hexagon of center radius two attains equality.

## Eight disks: exact center radius 2.586290620121738…

Let P(x)=x³−6x²−7x+16 and let x* be its unique root between 2.586² and 2.587². The polynomial has opposite strict signs at these two rational squares, and is strictly increasing throughout [2.585²,2.590²] since P'(x)=3x²−12x−7>0 there. Put V*=sqrt(x*).

For necessity restrict to V∈[2.585,2.590]; excluding the lower endpoint also excludes all smaller radii. A uniform unpushed upper endpoint J=1.062 works even up to V=2.600. Hence there can be at most one inner radius, because 2J²<4. There can be at most three outer rays because the exact outer gap lower bound at V=2.600 gives four gaps greater than one turn. Therefore four total antipodal rays force three outer plus one inner. With a=asin(1/V), two gaps contribute at least 4a, and the gap containing the inner at radius r contributes at least 2α(r), where α(r) is its lower angular separation from an outer. Since r≤J<sqrt(V²−4), α(r) is increasing with r on [1,J]. Necessarily α(1)≤π/2−2a. Both sides are acute angles, and α(1)=arccos((V²−3)/(2V)), so this condition is equivalent to (V²−3)/(2V) ≥ sin(2a)=2√(V²−1)/V². Squaring its positive terms gives P(V²)≥0. Thus V cannot be smaller than V*.

For sufficiency set X=V*−2/V* and Y=2√(V*²−1)/V*. Use (V*,0), (X,Y), (−X,Y), (0,1) and the four negatives. X²+Y²=(V*)², so the first three representative points are outer. X>1, Y>1 in the chosen interval. Within the four points of form (±X,±Y), any change in at least one sign gives distance at least two. The two horizontal outer points are separated by 2V*>2, and their nearest corner distance is √((V*−X)²+Y²)=2. The two vertical inner points are separated by 2, and each corner is at distance at least √(X²+(Y−1)²)=2 from each inner, by P(V*²)=0 and the foregoing sign-safe unsquaring. An inner-to-horizontal-axis outer distance has horizontal component V*>2. Thus every pair is checked. This gives enclosing radius 1+V*. No claim is made that this optimum holds without central symmetry or is new in the literature.

## Verified integer lower vector for the 28-disk search

In a hypothetically centrally symmetric 28-disk packing, choose the first j pairs by ascending radius. The restricted projection to these pairs stays centrally symmetric. Therefore, for the first six ordered projective radii, the exact optima for 2, 4, 6, 8, 10, 12 disks impose the independent lower bounds
1, √2, 2, √x*, 2√2, √(1+(1+2^(2/3)+2^(4/3))²/3).
For the integer comparisons used in the V93 exact search, weaker milliradii 1000, 1414, 2000, 2586, 2828, 3113 suffice. The Python replay verifies independent integer Taylor inequalities excluding the radius thresholds 2.586, 2.828, and 3.113; the 3.113 proof uses 830 exact radial cells. The final r6 lower threshold 3280 in the initial vector comes separately from the already kernel-audited V30. These projection bounds are valid for every projective packing, not only a radially maximal representative.
