# Arbitrary changes to opposite boundaries of a balanced central band

Scope: a paper theorem, with separate exact finite literal replay, for A109385.
This is not an unrestricted binate upper bound, not a formal Lean result, and
not the official H2 verdict.

## Central interval lemma

Identify a vertex with a subset of [n]; its rank is its cardinality.
A Boolean face is the full interval [u,v]={x:u⊆x⊆v}. A prime is an
inclusion-maximal all-true face. Let 0≤α<β≤n. Suppose truth is supported
in ranks [α,β] and every vertex in the strictly interior ranks is true.
Let L be the set of true rank-α vertices; let U be the set of true rank-β
vertices. Define

* L′ = {x: |x|=α+1 and no member of L is contained in x};
* U′ = {y: |y|=β−1 and y is contained in no member of U}.

Then the prime faces are exactly [u,v] for u⊆v with u∈L∪L′, v∈U∪U′.

Proof: if |u|≥α+2, choose i∈u. The new vertices in [u−i,v] have
ranks between |u|−1 and |v|−1, both in [α+1,β−1]; so the face could
not have been prime. The dual fact follows by adjoining any i∉v if
|v|≤β−2; added ranks are between |u|+1 and |v|+1. When |u|=α+1,
the same first move adds exactly one rank-α vertex, u−i, and otherwise
only interior vertices. Thus all such moves fail exactly when u∈L′.
When |u|=α, every such move adds a vertex supported below α. This includes
the case of no available move. The identical argument for the upper
endpoint gives U∪U′.

Conversely, the proposed pair is entirely true: only its possible bottom
of rank α and possible top of rank β fall outside the full interior, and
those agree with L and U respectively. If β=α+1, one endpoint allowed by a
primed set can lie on the opposite boundary; containment then forces
equality to the other endpoint there, whose membership in L or U ensures
truth. The failed unit endpoint moves above prove maximality since any
strictly larger containing face would contain one such extension.

Both endpoint families are inclusion antichains by definition. A
uniformly random maximal chain in the full n-cube therefore meets both
endpoints of at most one prime face. For a face of ranks l,h, the exact
probability of meeting both is l!(h−l)!(n−h)!/n!, as its chain permutation
puts the elements of u first, then v\u, then the complement of v. With

    W(n,l,h) = n!/[l!(h−l)!(n−h)!],

we obtain the exact weighted inequality

    Σ over prime [u,v] of 1/W(n,|u|,|v|) ≤ 1.

In particular the score is at most the largest W over the possible
endpoint ranks l∈{α,α+1}, h∈{β−1,β}, l≤h. No orientation premise and
no restriction on the number or arrangement of endpoint changes is used.

## Balanced central band with mixed modifications and arbitrary isolated tails

For n≥3, let w=⌊n/3⌋, a=⌊(n+1)/3⌋, c=⌊(n+2)/3⌋, and b=n−c=a+w.
One may also reflect, interchanging a and c. On the lower side independently
choose α=a (possibly delete arbitrarily at rank a) or α=a−1 (possibly add
arbitrarily at rank a−1, keeping rank a full if it is interior). On the upper
side independently choose β=b (possibly delete arbitrarily at rank b) or
β=b+1 (possibly add arbitrarily at rank b+1, keeping rank b full if it is
interior). Require every rank strictly between α and β to remain full.
Ensure rank α−1 and rank β+1 are entirely false whenever in [0,n].
There are no other restrictions on the two tails.

The score is at most S(n), the optimal symmetric score (the existing
symmetric-maximum theorem, not a statement that all functions are symmetric).

Proof: all possible central face ranks lie in the 3×3 list (a+i,b+j),
i,j∈{−1,0,1}, omitting l>h. Relative to W(n,a,b), the exact ratios are

| i \ j | −1 | 0 | +1 |
|---|---:|---:|---:|
| −1 | a/(c+1) | a/(w+1) | ac/((w+1)(w+2)) |
| 0 | w/(c+1) | 1 | c/(w+1) |
| +1 | w(w−1)/((a+1)(c+1)) | w/(a+1) | c/(a+1) |

(When w=1, the (+1,−1) pair is absent.) Each ratio is at most 1 because
w≤a,c≤w+1 and |a−c|≤1. The interval lemma gives central score ≤W(n,a,b).

A face meets all integer ranks between its endpoints. Thus no true face
can cross an entirely false rank. The central region and the two tails
have exact additive prime scores. The lower tail has support ≤α−2≤a−2;
the complemented upper tail has support ≤n−β−2≤c−2. Let B_n(k) be the
sharp arbitrary low-support bound previously proved (all-k-tail-sharp),
with B_n(k)=0 for k<0. The required n≥3k+1 holds at both caps:
a,c≤w+1, so nonnegative k≤w−1 and 3k+1≤3w−2≤n. Monotonicity of B_n(k)
in this range follows directly by its interpretation as the exact maximum
on nested support classes. The score is at most

    W(n,a,b)+B_n(a−2)+B_n(c−2)=S(n),

where the equality follows from the independently audited exact greedy
symmetric formula; the lower and reflected upper residual are precisely
those tail recurrences. The cases n=3,4,5 and a missing tail just use the
same formula with negative caps and absent out-of-cube ranks.

This allows two genuinely unrelated arbitrary endpoint modifications,
including opposite-side addition/deletion, and arbitrary isolated tails.
It does not cover simultaneous removal and addition in *two layers of the
same boundary*, internal holes, or tails that are no longer separated by
false ranks. In particular, adding at a−1 may make the old nearest tail
at a−2 adjacent; the theorem requires that layer to be false in this case.
