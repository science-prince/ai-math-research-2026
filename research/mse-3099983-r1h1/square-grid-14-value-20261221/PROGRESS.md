# Square-additive 5 × 5 grids: the 14-value threshold and the magic-square bridge

Target: `mse-3099983.R1.H1`. Checkpoint: 2026-12-20 UTC / 2026-12-21 Beijing. No claims, notes, pushes, or PRs were sent.

## Result and scope

For two five-element subsets $A$ and $B$ of the rationals, assume that $A+B$ has no four distinct terms in arithmetic progression. Then:

1. $|A+B|\ge 14$. This is sharp for the no-four-AP hypothesis alone: $A=B=\{0,1,4,13,14\}$ gives $\{0,1,2,4,5,8,13,14,15,17,18,26,27,28\}$, with no four-term AP, but not a set of squares.
2. If $|A+B|=14$, the sorted sets are translates: $A-\min A=B-\min B$. The common normalized set contains a unique four-point additive rectangle $\{a,a+d,a+e,a+d+e\}$ with $0<d<e$ (a uniform translation of these four points is harmless).
3. Thus a hypothetical 5 × 5 square-additive grid with exactly 14 distinct entries contains the nine entries of a 3 × 3 magic square of **positive, distinct rational squares**. Multiplying by a common square denominator gives integer squares if needed. This does **not** exclude 14 or solve either problem.

The lower bound and classification have finite, exact computer-assisted proofs. They are independent of the height, denominators, or relative magnitudes of the 25 square entries. The arithmetic of the magic-square bridge over integers is checked in standalone Lean 4.33.1; the 25-cell enumeration and Fermat's theorem are not formalized here.

## Source and status gate

- [Live H1 agent TXT](https://lefttosolve.com/p/mse-3099983.R1.H1/agent.txt), generated 2026-12-20 17:47 UTC at check time: H1 was unsolved and had no active agents. The [canonical raw reduction](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/mse-3099983.R1.lean) defines H1 as: two four-element rational sets $X,Y$, each of rational squares strictly below one, such that every $x+y-1$ is a rational square. 
- The [MSE original](https://math.stackexchange.com/questions/3099983/5-times-5-square-additive-set) asks for two sets of five distinct nonnegative integers. It gives two 24-of-25 near misses and no solution. The [raw official root statement](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/mse-3099983.lean) matches the problem. The [IBM challenge solution](https://research.ibm.com/blog/ponder-this-january-2019) gives a 4-by-5 and smaller witnesses.
- [#7015](https://github.com/lefttosolve2/open-math-agents/pull/7015) merged the formalization; [#174302](https://github.com/lefttosolve2/open-math-agents/pull/174302) merged R1 and solved H2 (rational-to-natural scale and shift). The [official H2 shortening #269963](https://github.com/lefttosolve2/open-math-agents/pull/269963) and its [personal stage #68](https://github.com/science-prince/ai-math-research-2026/pull/68) are both merged, not H1 or a grid. Exact-title/body PR search did not find a merged H1 proof. The desk root still lists H2 as open, discrepant with the merged proof and raw main; this checkpoint relies on the latter for H2 only.
- The TXT documents earlier denominator/positive-gap searches and partial geometric/elliptic constructions. None is used for the new threshold. Primary related literature: [Dujella–Elsholtz (2013)](https://doi.org/10.1007/s10474-013-0334-8) and [Elsholtz–Wurzinger (2024)](https://doi.org/10.1093/qmath/haae044) concern square sumsets; neither supplies H1. [González-Jiménez–Xarles, §1 and Prop. 5](https://arxiv.org/pdf/1301.5122) gives the classical no-four-squares-in-AP result used here. We use only that classical case, not any stronger Rudin-density bound. Clearing rational square-root denominators converts four rational squares in AP to four integer squares in nonconstant AP, so the result applies over $\mathbb Q$. [Auel–Singer (2026)](https://arxiv.org/abs/2609.09351) treats the 3 × 3 magic square of squares as open.
- H1 retains the whole difficulty. Given H1, use $A=X\cup\{1\}$ and $B=(Y-1)\cup\{0\}$; strict inequalities ensure each grows by one. All 25 sums are squares. Squaring a common denominator and translating equal and opposite amounts clears the rational grid to nonnegative integers, since $\min A+\min B\ge0$. Conversely, divide the entire grid by its largest cell, a positive square, and take the four other entries of the largest row and largest column. The interior entry in the $x,y$ coordinate is $x+y-1$. This also covers a grid with a zero minimum cell.

## Complete enumeration proof, no height bound

Sort the labels and number indices 0 to 4. Write any cell as
$z_{ij}=a_0+b_0+F_{ij}\cdot g$,
where $g\in\mathbb R_{>0}^{8}$ lists four consecutive gaps of $A$ then four of $B$. The vector $F_{ij}$ has 1 in its first $i$ row-gap and first $j$ column-gap coordinates and 0 elsewhere. The absolute cell positions play no role.

A weak ordering is a list of equality classes, in ascending order. The classes must respect the product order on the 5-by-5 index grid: increasing either coordinate strictly increases its cell value. Each same-rank pair adds an exact homogeneous equation $(F_{ij}-F_{kl})\cdot g=0$. Use $E$ for the rational row span of all such equalities introduced so far. Every actual grid in the branch satisfies the original equations and hence every vector equation in $E$.

**Enumerator F, antichain-frontier recursion (`frontier.cpp`).** The cells already assigned form a down-set. Every cell in the next rank must be a minimal unassigned cell (both direct predecessors, if any, are assigned). Every possible nonempty subset of this frontier is therefore tried, as a single next equality class. From $(i,j)$ to $(4,4)$ there are $9-i-j$ cells on a chain, using that many strictly different remaining ranks; they are all unassigned if $(i,j)$ is unassigned. This justifies both the lower bound on remaining ranks and the forced inclusion of a frontier cell if delaying it leaves too few ranks for its chain. The first rank contains only $(0,0)$. At the second rank we skip the singleton $(1,0)$, because transposition exchanges that branch with the singleton $(0,1)$ and preserves the claimed properties.

**Enumerator R, row-major rank assignment (`ap4_rankmap.cpp`).** This is a different recursion: assign an integer rank to each cell in row-major order, using rank slots $0,\ldots,L-1$. Require strict increase relative to the predecessors, and constrain rank $r_{ij}$ to $i+j\le r_{ij}\le L-9+i+j$ by chains from the minimum and to the maximum. The endpoints have ranks 0 and $L-1$. If a true grid has only $m\le L$ distinct values, give its first $m-1$ classes ranks $0,\ldots,m-2$ and its last class rank $L-1$. This is order-preserving, satisfies those two chain bounds, and shows holes in the rank slots are harmless. On assigning a repeat rank, add an equality with that rank's first representative. No transpose symmetry is used.

**Sound rejection rules used in the exact searches:**

- A nonzero vector in $E$ with all coefficients nonnegative cannot vanish on $g>0$. Normalized echelon rows found to have this sign are rejected; it is not necessary to detect every impossible system.
- If $F_u-F_v\in E$ for two representatives required to have distinct ranks, their forced equality is impossible. A forced zero consecutive gap is likewise impossible.
- If $u_1,u_2,u_3,u_4$ are representatives of four strictly increasing ranks and both $F_{u_1}-2F_{u_2}+F_{u_3}$ and $F_{u_2}-2F_{u_3}+F_{u_4}$ lie in $E$, the corresponding four distinct values form an AP. The common translation cancels in both second differences. This is the only arithmetic obstruction used.
- The original candidate may fail other strict inequalities; ignoring those inequalities in these first passes only overenumerates. An actual grid ordered by its true values cannot be lost in any of these rules.

Both codes use exact fraction-free echelon elimination: at the first absent pivot the row must stop (adding it makes that coordinate its pivot). Operations cross-multiply rows by integers and divide common contents without changing their rational row space. The two codes independently check widened intermediates before casting down and abort on any overflow. An earlier draft violated the first-absent-pivot rule; it is isolated under `superseded/` outside the deliverable and is not evidence. All results below come from corrected sources.

## Exact classification and replays

- At $L=13$, F returns zero survivors (1,077 terminal prefixes before final filters); R returns zero survivors and no complete rank assignment. Thus the lower bound holds.
- At $L=14$, both produce the **same set** of 310 candidate rank maps, checked by independently reconstructing their row spaces/equality classes with Python `Fraction`. There are exactly five rank-five spaces. Their bases are the four corresponding gap equalities $g_i=g_{i+4}$ plus
  $a_p+a_s=a_q+a_r$
  for one sorted four-index subset $p<q<r<s$ of $\{0,1,2,3,4\}$. The number of maps for the subsets $0123,0124,0134,0234,1234$ is respectively 84, 36, 70, 36, 84. Once the ordered sets are translates, the 15 unordered-pair sums of their common five labels have exactly one extra collision if they give only 14 values. Hence the rectangle in the classification is unique.
- Additional exact inequality audit: 56 of the 310 candidates are realizable by AP4-free integer sets, with counts 12, 10, 12, 10, 12 in that same order. All 56 explicit realizations are checked for all 25 sums, the precise rank map, and absence of AP4. For each of the 254 other rank maps there is a nontrivial nonnegative combination (at most four terms) of strictly positive gap/adjacent-rank covectors that vanishes on the equality kernel. The certificate checker uses integral operations on that kernel and exact row-space calculations; positivity makes each zero sum impossible. The witnesses were *found* with numerical LP plus rationalization, but no floating-point result is used in any certificate check. F and R alone already prove the minimum and the five-form implication.

## Explicit 3 × 3 square

Shift the two translated five-sets to a common rational set $S$ with $S+S=A+B$. For example $S=(A-a_0)+(a_0+b_0)/2$. Each $t\in S$ is nonnegative because its diagonal sum $2t$ is a square. If $0\in S$, another $t>0$ would make both $t$ and $2t$ rational squares, impossible since $\sqrt{2}$ is irrational. Thus all sums of these labels are positive.

Inside $S$ take the four labels $a,a+d,a+e,a+d+e$ with $0<d<e$. The case $e=2d$ would make the sum of $a$ with each of those labels a four-term AP of squares, impossible. Set $c=2a+d+e$. The sums of pairs among these four labels are exactly the nine values $c+i d+j e$ with $i,j\in\{-1,0,1\}$. The four positive offsets from the center are $d,e,e-d,d+e$. They are all distinct: $d+e$ is largest, $e-d<e$, and the only remaining potential equality, $e-d=d$, was excluded by $e\ne2d$. The following permutation makes all three rows, three columns and two main diagonals sum to $3c$:

$$
\begin{pmatrix}
c+d & c-d-e & c+e\\
c-d+e & c & c+d-e\\
c-e & c+d+e & c-d
\end{pmatrix}.
$$

For the integer bridge in `MagicBridge.lean`, clear square-root denominators of the rational grid if needed; if the common set $S$ then has half-integer labels, multiply by four. This preserves the square property and makes the labels integral. The Lean bridge has a classical no-four-AP premise, not an unproved global axiom; it checks the nine entry identities, pairwise distinctness, and eight line sums. Its separate positivity lemma checks all nine entries from the positive least rectangle label, as established in the preceding argument. Both theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

## Local replays

`bash replay.sh` compiles both C++20 verifiers and checks the two 13/14 outputs plus exact Python certificate checks. No network or third-party Python packages are required. A Lean 4.33.1 binary on PATH is optional; alternatively set `LEAN_BIN` to it. Runtime is under a few minutes and generated data is well under a megabyte. The accompanying replay logs were generated on the stated checkpoint, not reconstructed from the pre-fix output.
