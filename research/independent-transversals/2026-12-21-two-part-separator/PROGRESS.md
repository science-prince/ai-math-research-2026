# Two adjacent parts attached along a separator edge
This is a new two-part removal rule for weighted independent transversal counts, distinct from the old internal-path and single-ear gates. Each part has mass 2 and max weighted interpart degree 1 after dividing by d. Two parts U,V may have arbitrary mutual edges, and their only external contacts are P,Q. Both U and V may touch both P and Q. Conflict weights are in [0,1], and compatibility products count fractional independent choices.

For fixed pole vertices x,y with total masses a,b of neighbors into the two-part branch, let o be the weighted overlap integral of their forbidden sets. The two compatible measures r,t are at most 2 and sum to 4−a−b+o. The U–V conflicts cost at most min(r,t), using the degree cap in both directions. Thus F, the branch contribution, is at least rt−min(r,t). Define phi(s)=(2−s/2)(1−s/2), decreasing on [0,2]. If r>=t then t(r−1)−phi(4−r−t)=(r−t)(2+t−r)/4>=0; the reverse case is symmetric. Hence F>=phi(a+b−o).

Let A and B cap the per-pole branch spends a,b (each at most 1), S=A+B, and X,Y the maximum and minimum, respectively. Fix K>=0 and lambda>=1 with 
```
phi(S) >= lambda*(1−KAB),    lambda*K*X <= (3−S)/2.
```
For z=b−o in [0,B] use x'=A−a and y'=B−z. The difference phi(a+z)−lambda(1−Kaz) expands to the nonnegative endpoint slack plus
```
(3−S)(x'+y')/2 + (x'+y')^2/4 −lambda*K*(B*x'+A*y') + lambda*K*x'*y'.
```
The linear coefficients are nonnegative by the slope condition. Define k=(1−F/lambda)_+ so k<=K a(b−o) and symmetrically <=K b(a−o). Require K times the appropriate opposite masked mass to be <=1 for all active rows/columns; this guarantees new chord degree mass <= removed branch degree. Replace existing pole chord f by f+(1−f)k. For each pair its remaining compatibility times lambda is <= the original chord compatibility times F. Degrees stay capped. Restoring unscaled counts yields factor d²*lambda per eliminated two-part branch. Noninteracting branches each attached entirely to the surviving core may be eliminated successively, and the factors multiply.

If X>0, a sufficient overlap-free test is K=1/(2X), lambda=phi(S)/(1−Y/2)>=1: the unmasked arm totals are at most 2X. At these choices the endpoint inequality is equality and lambda<=3−S follows from (3−S)(1−Y/2)−phi(S)>=1−S/4>=0. In the symmetric case A=B=h<=1/2 it is lambda=2(1−h); if X=0 then F>=2 without a new weighted chord. The asymmetric profile A=2/3, B=1/6 gives exact factor 133/132.

## Witnesses and scope
* K4 plus K4 along a shared edge: put an identity matching on each part edge at d=5, with the same shared chord once. Each pole has degree 5, both added parts have quotient degree 3 (not ears in isolation), and the pole branch spends are 2/5, giving lambda=6/5. Direct graph count is (10*9)*(8*7)^2=282240.
* The cap profile A=2/3,B=1/6 is checked on an explicit unweighted d=12 graph.
* At d=20 take 35 active vertices per pole and 21 active vertices per branch part (both otherwise isolated on these four arms). Each pole-to-branch arm is (6,10)-biregular from seven cyclic groups of five and three and two shifts. Add an internal U-V matching on their other 19 vertices. Then A=B=3/5, each total arm mass 21/20, each active row's opposite masked mass 3/4. K=5/4 and lambda=56/55 meet the criterion. Both arm totals exceed 1 here; this is possible for two parts, not for a single ear whose entire mass is 2.

This is an exact structural paper theorem, not the full independent transversal conjecture. Lean checks nine scalar facts and Python tests 3,310 exact arithmetic cases and three complete graph counts/degree comparisons. No full graph Lean formalization or official validation. Kept locally pending GitHub cooldown.
