# Closing the equality case in the Erdős 628 separator bound

Use the previously checked exact wide H2 premises: finite vertex-critical G, chromatic number k, a≥3, a+b=k+1, k≥2a+2, G is K_b-free with an a-clique and at least b−1 common neighbors at each such clique. Assume there is no induced partition with chromatic numbers at least a and b. Write r=b−1=k−a. This is a restricted structural result, not a proof of the full registered theorem.

## Each side of a small separation requires at least a colors

Partition the vertex set into A,S,B with A,B nonempty and anticomplete. Assume t=|S|≤b. Let X=G[A∪S], Y=G[B∪S] and β=χ(G[B]). In any (k−1)-coloring of X, achievable by criticality, the boundary has at most t colors. If β+t≤k−1, color B from unused boundary labels of that same palette, which is legal because B has no neighbors in A. This contradicts k-chromaticity. Thus β≥k−t≥a−1.

Suppose equality β=a−1. Then necessarily t=b, and every (k−1)-coloring of X is rainbow on S: if at most t−1 colors appear on S, there are at least β available labels in the palette for B. For any s∈S, if χ(G[B∪{s}])=β, use an optimal β-coloring there and give the other t−1 boundary vertices distinct new colors. This yields a (k−1)-coloring of Y, because β+t−1=(a−1)+(b−1)=k−1, with a rainbow boundary. A permutation of the palette makes it agree on S with a proper (k−1)-coloring of X, giving the contradiction. Since one vertex increases chromatic number by at most one, χ(G[B∪{s}])=a for every s.

The partition into B∪{s} and X−s now forces χ(X−s)≤b−1=r, as otherwise it is a forbidden split. The reverse inequality follows by using disjoint palettes on the two sets. Thus χ(X)≤r+1=b. Because S has t=b points but no K_b, it contains two distinct nonadjacent points. Start from a b-coloring of X and put exactly these two points into one fresh color. This is proper and not rainbow on S; yet it uses at most b+1≤k−1 because a≥3. Contradiction. Therefore χ(G[B])≥a and by symmetry χ(G[A])≥a. In particular this applies to any single component of G−S chosen as one side when there is at least one other. The absent split consequently requires both χ(X) and χ(Y) to be at most r.

## Consequence for connectivity

The preceding palette-deficit argument (R47) showed t≥2a for every cut with t≤b, with χ(G[S])=a if t=2a; it also excludes such equality when both augmented sides have chromatic number exactly r. Here for t=2a≤b the augmented sides are at most r by the new pure-side argument, and R47's lower bound k−t+χ(G[S]) gives at least r. Thus the symmetric equality elimination applies throughout t=2a≤b, including the outstanding case b=2a. Every separator of size at most b therefore has size at least 2a+1. In particular the vertex-connectivity of every hypothetical counterexample is at least min(2a+1,b+1), with no minimum-order assumption. At (a,b,k)=(3,6,8), it is at least seven, whereas the previous bound was six. This does not exclude seven-connected counterexamples.

The graph arguments are paper proofs. Companion Lean material checks local implications; it is not an end-to-end formalization of wide H2.
