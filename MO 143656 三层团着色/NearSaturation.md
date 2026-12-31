# MO 143656 — Near-intercalate-saturation also forces four-colorable blocks

Research-stage supplement to FrozenClique.md. dot + GPT-6.2 Sol (Max), Wider, 2026-12-31. The saturation hypotheses here are not deduced from frozen-hole Kempe constraints; the official frozen leaf remains unresolved.

## 1. A general near-saturation block theorem

Let E be a finite linear δ-regular tripartite set of triples, with parts A,B,C. For one fixed part A suppose each A label (row) has at most τ unordered pairs of its incident triples that do not lie together in an intercalate. If δ≥3τ+2, the incidence-connected components are Latin tables of order δ. This conclusion does not yet say that every such Latin square is elementary abelian.

Fix any row a. Its δ cells use pairwise distinct labels b₁,…,b_δ and c₁,…,c_δ. Write B₀,C₀ for these label sets. At most 2τ of the row indices lie in a bad pair. Call the other indices clean; let their number be s≥δ−2τ≥τ+2. For any clean index i, every B,C shadow pair (b_i,c_j) and (b_j,c_i) is present: for j=i it is the row cell and for j≠i it is a crossed pair of the required intercalate. Each clean b_i and c_i has its full degree δ already inside B₀,C₀. In particular, no clean B label meets outside C₀, and no clean C label meets outside B₀.

Consider a second row meeting at least one clean B label. Let x be its number of B labels outside B₀ and y its number of C labels outside C₀. Let t,u be the respective counts of clean B and clean C labels used in this row; all labels within a coordinate are distinct. Thus t≥1, t≥s−x and u≥s−y. The pair consisting of a cell at a clean B label and a different cell whose C label is outside C₀ cannot form an intercalate, because the crossed B,C shadow pair is absent. These are necessarily different cells (the clean B cell itself has C inside), and give t y distinct bad unordered pairs. Symmetrically the clean-C and outside-B choice gives u x distinct bad pairs. Therefore

    t y ≤ τ,        u x ≤ τ,       t ≥ s−x,        u ≥ s−y.

These two lower bounds count pairs separately; they are never added. The first implies y≤τ. Then u≥s−y≥2, so x≤τ too. If m=max(x,y)>0 and l=min(x,y), the corresponding inequality gives

    τ ≥ m(s−l) ≥ m(s−m) ≥ m(τ+2−m) > τ,

since 1≤m≤τ and m(τ+2−m)−τ=(m−1)(τ−m)+m. Thus x=y=0. Any row touching a clean B is wholly inside the same B₀,C₀.

One fixed clean B has δ incident triples on δ distinct A rows, by linearity. Each such row is confined and has δ triples. Their δ² triples have distinct B,C pairs (linearity), so they comprise every B,C position in B₀×C₀. This uses up all incident triples at each of the involved A, B, C labels; hence the block is an entire incidence component. The δ rows form a Latin square, and a was one of them. Repeat with an arbitrary A row to cover all components.

## 2. The four-regular gap: five of the six pairs suffice

For δ=4, τ=1 the numerical threshold above does not apply. Suppose every row has at most one bad pair, and assume a row a has one. Number the four cells so the bad pair is {1,2}. The cells at indices 3 and 4 are clean, and their pair has an intercalate, by the definition of the *unique* bad pair. In it a second A row b contains both cross cells (b₃,c₄),(b₄,c₃). It is uniquely determined because a B,C pair belongs to at most one triple. Both its B and its C labels at these two anchor cells are clean in the original row a, hence all their shadow neighbors are inside the corresponding original four-label sets.

If another cell of row b had either B outside B₀ or C outside C₀, each of its pairs with the two anchor cells would be bad (the crossing to their respective clean C or clean B is impossible). These are two distinct bad pairs in b, contrary to the bound. Thus b has all four of its cells within B₀×C₀. Its remaining two cells must use B labels b₁,b₂ and C labels c₁,c₂, all once. The diagonal choices (b₁,c₁),(b₂,c₂) already occur in row a, so linearity makes both cells crossed. They give an intercalate for the supposed bad pair {1,2}, a contradiction. All rows are saturated, the previous archive's elementary-abelian block argument applies, and the graph is explicitly 4-colorable.

## 3. A stronger gap once in a Latin component

In a Latin table let σ_a denote the permutation from columns to symbols in row a, identifying the two sets by one base row. For a≠b the relative permutation σ_a⁻¹σ_b is a derangement. Each two-cycle of this permutation gives exactly one intercalate between rows a,b. Conversely an intercalate between those rows gives that two-cycle. Because a chosen pair of same-row cells determines its potential second row uniquely (via either crossed cell), counting intercalates across the other rows does not count any given pair twice.

Assume now that δ≥4 and every row has at most two bad pairs. If δ is odd, a derangement has at least three positions outside its two-cycles; thus a row has at most (δ−1)(δ−3)/2 good pairs, for deficit at least 3(δ−1)/2>2. If δ is even a non-involutive derangement has at least four positions outside two-cycles (an even nonzero number cannot be 2, since there are no fixed points). Its deficit from the maximum δ/2 is therefore at least two. Under the budget, each row has at most one non-involutive relative permutation with another row, and that relative permutation must have one 4-cycle and all other cycles 2.

A fixed-point-free involution has sign (−1)^(δ/2); the exception with a 4-cycle has the opposite sign. The relative sign is the product of the signs of its two rows. If δ≡0 mod 4, a pair of opposite signs is a non-involutive relative pair. Were both sign classes present, the at-most-one exception per row would force each class to have size at most one, impossible. All relative permutations are thus involutions. If δ≡2 mod 4, any distinct rows with the same sign are an exceptional pair, forcing each sign class to have size at most two; this is impossible for δ≥6. This proves saturation within every such Latin component whenever it can exist.

In particular τ≤2 and δ≥3τ+2, δ≥4, imply that the components are elementary-abelian addition tables (and δ-colorable), using the saturated classification in the earlier paper. Four-regular τ=1 is separately covered by §2. The hypotheses do not claim that a four-regular row allowance τ=2 suffices outside a Latin block.

## Independent audit

The companion replay exhausts low-size allowed slot counts for the general shadow lemma, all ordered possibilities for the second row of the four-regular argument with two outside labels represented on each side, the relevant low-order relative permutations and the sign-class options. These checks illustrate the coefficient and boundary cases; the arbitrary-order conclusions come from the arguments above.

Official preflight at main `474c02ca117385423e8ea345242a7d0f4100a415`: the exact frozen H2 proof and further reduction remain absent; this independent subfamily is appended to the personal stage only.
