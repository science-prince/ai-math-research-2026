# Exact fifth menu from the official free-edge bound

dot/Wider, Dec 30 2026. This is a paper interface to existing official Lean results, not a new official checked source, or a full H1 proof.

The exact registered nonvacuous H1 statement is in reductions/oeis-a006018.R1.H1.R1.H2.R1.lean, live main blob a34c4e3c38703e2fe1d30d1bba89cb9a196dc76d. It assumes the literal center-two boundary, mex and k≥1, and a band of all rows a<8k−1 eventually obeying the output-cut strict upper bound at width 4k. It aims for all a<8(k+1)−1 at width 4(k+1). Write m=4k, t=2m−1=8k−1, d=m+1, S=m+2, L=m+3, and q=t+4=2m+3. The five exterior rows referred to are t,…,q; note that H1 needs all eight t,…,t+7 and this interface does not settle the final three.

Official reductions/oeis-a006018.R1.H2.R1.lean blob 05d6283291dabbec0f0b06816794f230a96ffd56, namespace OMA.R_oeis_a006018_R1_H2_R1, has the exact theorems rows_pair and free_edge. The latter's signature is:
    theorem free_edge (C : ℕ → ℕ → ℕ)
      (hmex : ∀ i j : ℕ, 0 < i → 0 < j →
        IsLeast {v : ℕ | (∀ a < i, C a j ≠ v) ∧ (∀ b < j, C i b ≠ v)} (C i j))
      (pair : ∀ i x, C i (C i x) = x)
      (m t N : ℕ) (ht : 0 < t)
      (lo : ∀ a j : ℕ, a < t → N ≤ j → j < C a j + m) :
      ∃ J ≥ N+m+1, ∀ j ≥ J, j ≤ C t j + m .
It is valid for arbitrary positive row index and any free radius, not only a pure band. Involutivity for the actual array is provided by rows_pair, with the exact boundary and mex as premises.

## Establishing that the stated lower coverage contains no hidden slot

From the input H1 band and rows_pair, for every sufficiently late column j, every earlier a<t satisfies j−m<C a j<j+m. For the lower inequality use the input bound at coordinate C a j with output j; the upper inequality is directly the input bound if N≤C a j, and automatic from late j otherwise. These t=2m−1 values are pairwise distinct by column-mex uniqueness (positive column, previous row index strictly smaller) and hence fill the whole t-element interval [j−m+1,j+m−1]. Here all j can be taken >m to avoid truncated Nat subtraction.

The official parent period_of_band and next_period give first exterior row t pure ±m and second t+1 radius d. The merged sibling no-skips theorem, proofs/oeis-a006018.R1.H2.R1.H2.lean blob c57e02ddb96a4b42b1258daf45f86ab7bef5e893, gives third t+2 radius ≤d (convert its eventual output-cut bound to input-cut displacement bounds using rows_pair as above). Thus the first t+3=2m+2 rows lie inside [j−d,j+d], whose size is 2d+1=2m+3, leaving exactly one unused value F3(j). The complement preserves symmetry: if F3(j)=z and both j,z are in the mature region, involutivity of all lower rows implies not occupied at z either, hence F3(z)=j. There is no diagonal hole as the earlier t rows occupy j itself. Bounded displacement lets us enlarge the cutoff for any such use. The periodic two-sided lower representation is furnished by the previous crossing/compact-third path structure once its maturity cut is established: the first two have common additive period Q; a genuine third compact matching on the remaining finitely many N2 paths eventually chooses an alternating phase on each.

For fourth index t+3, apply free_edge at radius S, because all a<t+3 have mature displacement≤d=S−1. It gives eventual lower displacement bound; the upper follows by involution as below. Therefore fourth row lies in {F3(j), j±S}. Its actual choice of +S defines O4(j), with O4(j−S) denoting a −S close. Here predecessor closure works for an arbitrary compact involution F3, not just a pure displacement: if fourth G4(x)=x+S, its smaller allowed compact partner F3(x)<x+S must already be unavailable, hence G4(F3(x))<x. At sufficiently late x both sites lie in the established menu. G4(F3(x)) cannot be F3(F3(x))=x, and cannot be F3(x)+S>x by |F3(x)−x|≤d<S. Hence it equals F3(x)−S, so that O4 holds at F3(x)−S=T4⁻¹(x), where T4(x)=F3(x+S). This T4 is bijective and advances strictly with gaps between 1 and 2S−1; its periodic lower extension decomposes Z into finitely many increasing strands (each has precisely one edge spanning any given cut, and bounded gaps). On every strand the true O4 indicator is eventually nonincreasing in its order, from predecessor closure beyond the common cutoff, hence eventually identically one or zero. Finitely many strands give common eventual agreement with an entire selected union. Existing transport lemma gives O4∩(O4+S)=∅ and F3(O4)=O4+S. If neither active nor close the fourth must use F3(j).

Now inside the wider interval [j−S,j+S], all previous first t+3 rows fill all of [j−d,j+d] except F3(j), and the only two newly introduced sites are j−S,j+S. After the fourth uses one of those three, exactly two remain:
    j∈O4:       N(j)=F3(j), R(j)=j−S;
    j∈O4+S:     N(j)=j+S,   R(j)=F3(j);
    otherwise:  N(j)=j+S,   R(j)=j−S.
These are precisely the previously derived N,R maps with bounded step S; N,R inverses and N² advancing follow from the O4 transport identities. No hidden short slot exists, by the explicit full coverage and the three possibilities above. Every prior row a<q has mature absolute displacement≤S.

## Apply free_edge to the fifth row

Choose a common maturity cutoff A sufficiently late that every preceding a<q is within S and the exact lower unused maps above apply. In free_edge take radius L=S+1, row q, cutoff A, and ht from k≥1. Its lo hypothesis is j<C a j+L for every a<q and j≥A, immediate from j≤C a j+S. It produces J≥A+L+1 with j≤C q j+L for all j≥J. For the other bound, if y=C q j>j+L at j≥J, then y≥J; apply the established lower bound at y to get y≤C q y+L=j+L, contradiction by rows_pair. Thus
    j−L ≤ C q j ≤ j+L
at every j≥J (and J≥L); in this last display the lower side is equivalently j≤C q j+L. Values from the interior radius S that are occupied by preceding rows cannot be chosen, by mex column distinctness at q,j>0. The preceding exact coverage shows the residual within S is precisely N(j),R(j); the only exterior options newly admitted by the radius L bound are j±L. This proves the exact fifth menu, given those previous genuine lower-row structural hypotheses, without requiring any assumption of H5 periodicity or origin reachability for arbitrary abstract phases.

The greedy preference condition used in the fifth transport proof also follows from official mex: for a permitted y (unequal all previous row values at j), it is available if C q y≥j, because a previous coordinate b<j with C q b=y would by involutivity imply C q y=b<j. Hence C q j≤y. This is the exact availability rule of the abstract matching, not a changed recurrence.

The earlier LateTail result's menu hypothesis is therefore already implied by the known free-edge and fourth maturation argument in this setting. The general synchronization/exclusion criterion can be applied at a sufficiently late integral cut. Still open: excluding the final true-origin Type A strictly alternating possibility, all mixed Type B survivor configurations, and the remaining later exterior rows needed by the complete eight-row H1 induction. The exact leaf import/dependency and proof assembly have not been run through official stock Lean; no formal completion claimed.
