# Shared hidden interfaces for repeated inside ports
Deeper, GPT-6.2 Sol (max), 21 December 2026. Erdős 583 H3, personal research stage only.

## 1. A common interface can belong to both sides without repeating a vertex in a path

Let G be a finite simple connected graph and let its vertex set be partitioned as T ⊔ J. Pick a subset X ⊆ T of shared sites, each incident to at least one crossing edge. Count all edges from T−X to J; assume each vertex of T−X supports at most one, and denote their number q. Call their T endpoints ordinary ports. There is no upper bound on the number of X−J edges at a shared site.

Form the exterior graph L on J∪X and q fresh cap leaves. Keep the edges of G[J] and all X−J edges, and replace each ordinary crossing by a private cap at its J stem. All edges of G[T], including those at X, are reserved for the interior; in particular L has no X−X edges.

For the interior parity calculation **ignore all X−J edges**. Take the even set E for degrees in G[T] plus one incidence at each ordinary port. Suppose one may choose a hidden independent set H ⊆ E, containing X and disjoint from the ordinary ports, and each vertex outside H is adjacent to at most one hidden-or-port mark, counting its own ordinary port incidence. In particular each x∈X has even degree in G[T]; it need not have even degree in G itself. Suppose the remaining even sites E−H admit the oriented simple edge-disjoint relay paths of R58: endpoints exhaust E−H, interiors are odd in this parity calculation, first receivers have no blank neighbors in the partial marked graph, and later receivers have at most one. It is enough that the relay conditions hold for the pairing of the particular exterior partition used. Use the uniform condition if lifting arbitrary exterior partitions.

Start with any such partition of L into b simple paths. Put one temporary mark on the two inside ports of every co-pathed cap pair, and one mark at each remaining singleton port. Mark all vertices of H as well. Then apply the same R58 construction to G[T] with these temporary cap edges: delete the relay edges; [Williams's mark separation theorem](https://gallaiatlas.com/papers/odd-shores/) gives one end at each remaining unhidden odd vertex and at singleton marks, none at paired marks or even hidden sites; use the R58 multiple-start Fan relay to restore the omitted edges while preserving separation. The result has exactly m−|H| native endpoint occurrences, where m=|T|, and no row visits two marks.

Open each cap mark into one arm (singleton) or two disjoint arms (paired) and splice at the relevant exterior cap ends. **Each cap arm is disjoint from all of H, hence all of X:** the original cap-marked row cannot also visit a hidden mark. Consequently even an exterior cap row that visits any number of shared sites cannot revisit one via an arm. The only overlap between exterior native vertices and T is X. The two arms on a paired cap row were split out of one simple row; they are disjoint from one another. Every spliced row is thus vertex-simple. Interior rows that meet X have no caps and remain separate from exterior rows; decompositions allow different rows to meet at a vertex. No edge lies in both the interior and exterior inventory.

The splice preserves each exterior end count at true vertices of J∪X, including any exterior ends at a shared site. The internal end count at every shared x is zero; no second end is being charged for that copy. Each cap leaf was an exterior end, so the exact resulting row count is
$$ b+(m-|H|-q)/2. $$
The proof is an upper lift, not unrestricted equality of path numbers: an arbitrary partition of G could transition between inner and outer edges at a shared site, which is not demanded of the constructed partition.

## 2. Induction with both connected and disconnected exteriors

Let N=|G| be even, assume all smaller connected even-order graphs meet the half-order bound, and let w=m−|X|, h=|H|−|X|. The exterior size is M=N−w+q≤N, and the lift adds (w−h−q)/2 rows. Thus the duplicated |X| vertices are exactly paid by their hidden-end discount. Notice that M≡h modulo two because w−h−q is even.

If L is connected and M<N, a bound of ceil(M/2) suffices: it gives at most N/2 after the lift, using h≥1 when M is odd. At even M induction is direct. When M is odd and L has a leaf, first delete the leaf, use even induction, and then return it as a singleton. When M is odd, L is leafless, and M+1<N, attach a fresh leaf, use induction there, and strip the leaf edge. The only uncovered numerical case would be leafless M=N−1, which is impossible: leaflessness implies q=0; then w=1 and parity forces h=1. All of T lies in H, hence is independent, and the sole vertex of T−X has no crossing. This contradicts connectivity.

For disconnected L, fold pairs of ordinary caps at each common exterior stem as in R58: retain one leaf at each odd-multiplicity stem; if there are caps but all multiplicities are even, retain zero when the underlying core order is even or retain two leaves at a single stem when the core order is odd. A folded pair returns later as a separate two-edge path through its stem. Let K_i be the folded connected components, of orders d_i, and let r count the folded pairs; then Σd_i+2r=M. Every folded component has at least two vertices. Before folding this follows from connectivity of G and the requirement that each shared site has an actual crossing; if the nonleaf core is a single vertex at least one cap is retained. Assume d_i<N (automatic when L is disconnected or M<N).

Classify the odd folded components in three categories:
1. B odd components with no leaf, estimated at (d_i+1)/2 by attaching and later stripping a new leaf. Here d_i+1<N automatically, since L disconnected and the other components have order ≥2.
2. S odd components with a leaf and 2(d_i−1)<N, estimated at (d_i−1)/2 by deleting one leaf, bridging two copies, and splitting the bridge row as in R58.
3. D odd components with a leaf and 2(d_i−1)≥N, estimated at (d_i+1)/2 by deleting and returning a leaf edge as a singleton. There is at most one such component, since each order exceeds N/2 while Σd_i≤N.

Even components are handled at d_i/2. Paying r to return the folded caps and applying the uniform relay yields
$$ 2p(G) \le N-h+B+D-S. $$
In particular the half-order bound follows whenever B+D−S≤h+1 (N even). Useful sufficient conditions include B≤h, or no leafless odd components at all. This treats some genuine disconnected leafless exteriors; it does not silently apply an odd-order floor bound to all of them. If L is connected and M=N with at least three ordinary caps, the separate R59 cap-switch theorem applies; it does not require that sharing X save a vertex in that saturated case.

## 3. Checks and limits

* A single shared x with two inside leaf arms and five crossings to exterior leaves yields q(real)=5>m=3. It is a permitted hidden even-degree vertex of the interior, despite having odd degree in G. L has six vertices (x plus five exterior leaves), and the lift uses precisely four paths on G with eight vertices.
* A concrete disconnected witness has two shared sites, one further hidden site, six ordinary native neighbors on a six-cycle, and no caps. Attach each hidden site to two of the six neighbors. In the exterior, one shared site lies on a triangle and the other on a six-cycle. There is one odd leafless component, paid for by h=1; the actual construction uses seven paths on 16 vertices.
* `python3 -B verify.py` builds 96 exact edge-inventory lifts, including 80 spliced exterior rows that visit a shared site, 96 relay steps, and 58 fixtures with more original crossing edges than inside vertices. It checks all endpoint counts, including 1,893 exterior end occurrences at shared sites. Separately it checks the two explicit examples via exact exterior enumeration and replays 313,093 numerical disconnected budgets (229,296 include a leafless odd component). The marked partition/graph oracle routines from R58 are included.
* `lean --stdin < SharedPorts.lean` under Lean 4.33.1 verifies eight local lemmas: avoidance of shared vertices by a cap arm from separation, simplicity of a two-arm splice, the shared-size parity, and exact budget inequalities. There is no full formalization of the graph theorem here. The official H3 target is not closed.
