# Four-part core with rooted branches
Stage for Value2 #3. Let each of n parts have size 2d (d>=1), with interpart conflict degree at most d. Use counting measure divided by d in each part, so each has mass 2; a transversal count in these units is multiplied by d^n. The setup permits a completely arbitrary four-part core. At any subset of its parts attach nonempty branches with no other contacts, from the earlier rooted cactus/book envelope classes (see personal PR #275); the precise input used here is that their product of conditioned normalized counts at a marked root of total external spend t is at least (3/4)(2−t). This is not a claim about arbitrary nested dense cores.

## Trimmed core estimate
Fix x in one core part. If t_i is its spend into the other part i, write s=t_1+t_2+t_3<=1 and q_i=2−t_i for the available measure there. The three residual conflict masses w_ij satisfy sum_j w_ij<=q_i by the degree cap. The union bound gives the number F(x) of compatible completions at least q1 q2 q3−sum_{ij} w_ij q_k. The nonnegative dual values y_i=(q_j+q_k−q_i)/2 satisfy y_i+y_j=q_k, giving a debit at most sum_i q_i y_i. Expanding,
F(x)>=2−2s+s²/2−t1 t2 t3 >= 1/2−1/27=25/54.
The final step is AM–GM and 0<=s<=1. Consequently, for core spend s_i and uniform mean m_i on marked part i, the integral of s_i over viable core tuples is at least (25/27)m_i, since the root part has measure 2.

## Attachments
Let C be normalized core count and e=1−sum_i m_i/4 in [0,1]. Use the refined four-part bound from our earlier #288 work, C>=2+10e−8e², and the union bound C>=16e. In particular C>=2+6e, using the first bound at e<=1/2 and the second at e>=1/2. Write k for the number of marked parts and M for the sum of their spreads m_i. Conditional independence of the branches gives a pointwise multiplying factor of at least (3/4)^k times product_{i marked}(1+s_i), using t_i external <=1−s_i. For k=1,2,3 use product>=1+sum s_i and 4e>=k−M to get
(3/4)^k [C+(25/27)M] >= (3/4)^k [2+(25/27)k] >= 129/64.
For k=4 write delta=4−M=4e. One has product>=max(1+sum s_i,2 sum s_i), by grouping into two pairs and applying (1+a)(1+b)>=max(1+a+b,2(a+b)). Hence:
* delta<=1/2: use the 2 sum bound; (3/4)^4 (50/27)(4−delta)>=525/256.
* 1/2<=delta<=1: use 1+sum and C>=2+(5/2)delta−delta²/2; the resulting lower bound is increasing on this interval and is >=4125/2048.
* delta>=1: use 1+sum and C>=4 delta; lower bound >=549/256.
Thus a nonempty attachment of the stated type yields at least (4125/2048)d^n.

For a single triangle attached to the core, fix its shared vertex x. If a>=b are its spends into the two triangle parts and t=a+b<=1−s, the union bound for the remaining two parts gives at least (2−a)(1−b). At fixed t, minimizing in b in [0,t/2] gives (2−t/2)(1−t/2)>=3/4+s+s²/4. Integrating against F, and using C>=2+(3/2)(1−m) for the marked part and the trimmed estimate, gives (3/4)C+(25/27)m>=131/54. This proves the strict (131/54)d^6 bound for this particular six-part structure and does not need any five-part result.

A six-part connected quotient having a cut vertex and no leaf splits at some cut into components of sizes 2 and 3. The two-vertex component must make a triangle with the root, because a leaf is excluded; the three-vertex component and root are the four-part core. Thus the result handles this entire class unconditionally. Disconnected cases and the leaf cases reduce to n<=5 with the community BeiningWu five-part paper argument (Dec 19, 20:56 UTC official agent note); these corollaries are not new five-part proofs. A compatible choice from a leaf always extends in at least d ways.

The paper proof also extends to edge weights in [0,1] with weighted degree cap d and normalized valid product (independent conflict coins per possible selected pair); the four-part dependence patterns use conditioning and distinct edge events. Lean checks seven rational arithmetic declarations, not the graph integration, the weighted lift, or a stock official theorem.
