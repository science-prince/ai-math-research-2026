# Weighted box certificate for stable narrow belts

Status: rigorous incidence reduction and analytic bound, with an exact finite replay for widths 0 through 4. This is not a global A109385 solution and not a Lean/stock official proof. The target below is **any subset of a fixed full rank belt**, not arbitrary Boolean truth sets.

Let a,p,d be nonnegative integers and n=a+d+p. In the n-dimensional Boolean lattice, let F lie in the belt of ranks a through a+d. A prime is an inclusion-maximal face [C,E] contained in F. The full belt has exactly W = binom(n,a+d) binom(a+d,a) primes: all d-dimensional boxes [A,T] with |A|=a and |T|=a+d. Indeed every contained face is a subface of at least one such box.

Each global prime [C,E] survives as a prime of the local truth table F intersected with every box [A,T] containing it: any larger face of the local function would also be a larger face in F. Inside each such box, the prime has i=|C|-a fixed ones and j=a+d-|E| fixed zeros among the d free coordinates. The number of boxes containing it is binom(a+i,i) binom(p+j,j), because one independently chooses A from C and T\E from the n-|E|=p+j points outside E. Its reciprocal therefore charges exactly one unit globally. Thus
    p(F) <= sum_[A,T] sum_(Q in local primes) 1/(binom(a+i(Q),i(Q)) binom(p+j(Q),j(Q)).

If a,p >= d and d <= 4, all local sums are <=1. We may check a=p=d since each denominator is nondecreasing in a,p. The independent exact integer-score replay enumerates all 2, 4, 16, 256 and 65,536 local truth tables for d=0,1,2,3,4. Every face is marked contained via its two immediate parallel facets; it is prime exactly when contained and none of its immediate parents is contained. Results scaled by the denominator LCM are exact safe integers; the maximum equals that scale in every tested dimension. The full local cube is an equality witness. Consequently no pattern or number of deletions can improve a rank belt of such width and margins, in arbitrary ambient dimension.

For arbitrary d >=1 there is an unconditional analytic bound if a,p >= 2d-1. For any local face of codimension s=i+j,
   binom(a+i,i) binom(p+j,j)
   >= (2d)^s/(i!j!)
   >= 2^s binom(d,s).
The second inequality uses i!j! <= s! and d^s >= d(d-1)...(d-s+1). The prime faces are an inclusion antichain. Uniformly choose an initial d-cube vertex, then independently a uniform permutation of d coordinates, and successively free them. A prescribed face of codimension s appears with probability 1/(2^s binom(d,s)), so the sum of these probabilities over the antichain is at most one. For d=0 each local table has at most one prime. This proves the weighted box bound and thus global deletion stability of these narrow belts.

**Counterexample to the pointwise certificate at the balanced margins:** d=8, a=p=8. Delete from the local d-cube the opposite vertices 00001111 and 11110000. A prime is exactly a face fixing one coordinate opposite the first hole and a different coordinate opposite the other. Of their 8*7=56 choices, 16 fix two ones, 16 fix two zeros, and 24 fix one of each. The local weighted mass is 32/binom(10,2)+24/9^2=136/135>1. The exact sample replay locates this same violation. Thus the pointwise argument cannot resolve balanced belts of all widths, even before unrestricted truth sets; it is NOT a counterexample to the ambient belt claim because most overlapping boxes do not display that two-hole local pattern.

The replay for d=5 through 8 uses only 35,000 cases in each dimension, including seeded central antipodes. d=5,6,7 have no violation in these samples; only d<=4 is exhaustive. d=8 has four violations in the sample, including the exact two-hole witness.
