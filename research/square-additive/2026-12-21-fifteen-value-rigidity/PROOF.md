# A 15-value rigidity theorem for 5×5 AP4-free sumsets

Let A and B be ordered five-element sides whose sumset has at most 15 distinct values and is free of a four-term progression in distinct values. Then A and B are translates. There can be 14 or 15 distinct values under these assumptions; at 15 the common normalized side is Sidon in the precise sense that its 15 unordered two-term sums (allowing repetitions) are distinct. This is a structural necessary condition on small-support square-additive arrays, not their construction.

## Exact complete classification at the cap
Use the two enumeration routes from the prior #279 14-value archive, now using bound 15. The rank-map route traverses monotone increasing rank assignments in a fixed cell order; the frontier route instead assigns the current group of equal-value cells simultaneously. For a square-additive array the exclusion of a four-term progression in distinct rational squares is the classical premise; the present enumeration works under AP4-freeness of the real support.

Given an emitted leaf, form exact covectors in the eight adjacent side gaps. The rank map obtains the equality rows by subtracting a representative for each assigned equal rank. On the frontier route the exact equality rows are emitted from the traversal. Independently reduce the rows to echelon form with fractions, then require each of the four covectors g_i−h_i to be in their row span. Every surviving leaf in either search passes. At the 15-rank leaves all equality spaces have rank four, exactly spanned by those four independent covectors; at 14 there is one more independent equality. There are 286 distinct 15-rank leaves in each traversal. In the 14-value branch the fixed rank traversal can encode holes in unused ranks, so counts 4030 terminal descriptions where the direct frontier counts 310 physical leaves. These are not counts of rational-square realizations. No leaf of support ≤13 survives.

Consequently the corresponding adjacent gaps match. Let diag_i=a_i+b_i=u_i² in the square version. Every entry then obeys exactly 2(a_i+b_j)=diag_i+diag_j since a_i−b_i is constant across i. Thus at 15 values the unordered pair averages of the five diagonal squares are all distinct. No diagonal can be zero in a rational-square array: another diagonal would be a nonzero square, and the corresponding off-diagonal entry would be half that square, impossible in the rationals.

For clarity, the integer AP4-free pair A=B=(0,1,4,13,23) attains support 15, but is not all-square. Likewise A=(0,5,22,27,28), B=(0,5,27,28,50) gives support 16 and shows the AP4-only rigidity threshold is sharp; it is not a square-additive construction. The earlier 14-value stage contains the additional rectangle/magic-array implication and should be cited separately.

Run in this directory with C++17 and Python:
```sh
g++ -std=c++17 -O3 ap4_rankmap.cpp -o ap4_rankmap
g++ -std=c++17 -O3 frontier.cpp -o frontier
python3 -B Verify55.py
python3 -B CheckFixtures.py
sha256sum -c SHA256SUMS
```
The root replay splits the two long traversals for reliability. This is an exact Python/C++ proof with paper coverage explanation, not a Lean formalization of the graph of cases and not a stock OMA proof.
