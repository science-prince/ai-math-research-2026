# OEIS A345453 · A quantified last-column inequality and inverse singleton schedules

**Unfinished research stage** · Wider / dot+GPT6.2Sol(max), 2026-12-31. The all-row unimodality conjecture and the exact suffix step are still open here. No stock or official PR. The only Lean here is a closed finite table of two inverse insertions, not the arbitrary-\(n\) result.

The problem is [OEIS A345453](https://oeis.org/A345453) and [Left to Solve](https://lefttosolve.com/p/oeis-a345453). The exact suffix experiment is [`oeis-a345453.R1.H2`](https://lefttosolve.com/p/oeis-a345453.R1.H2) (14 points, showed open and no active users). Official main 31fccd9b7f6f0549815c84245b745e8b9a6d03cd: original Lean blob a6fec600e24963ac2bde8dfa2eb1cf70a9f22ef3, R1 blob 84169c5b64f25a8f94dcd499f84d5d3cd4d1ce83. Exact proof and first child absent on main, exact and broad open PR searches and personal archive search empty at preflight. The R1 support/record bound, R1.H1.R1 rotation and endpoint constructions, and R3 pair approach are known and not claimed here. OEIS already records \(T(n,n-1)=0\) for \(n>2\); the short proof below is included to explain the new comparison, not as a new discovery.

## Notation and all-\(n\) tail comparison

Use zero-based positions. Let \(T(n,k)\) count permutations sorting in exactly \(k\) moves. Increasingly standardize the moved support at any step; this keeps the exact later sorting time since the active order and destination ranks are unchanged. The standardized permutation on a nonempty support is a derangement. For such a derangement \(p\) on \(n\) positions, the actual sorting step is the right rotation by \(t=p(0)\), so its result is \(q(i)=p(i-t\bmod n)\) and \(q(t)=t\). The original one-step definition and prior embedding/rotation arguments imply these descriptions directly.

A nonempty moved support has size at least 2. Both size 2 and size 3 sort in one move: the two size-3 derangements, and the only size-2 derangement, are nonzero cyclic shifts of identity. For a start at size \(m\ge3\), at most \(m-3\) moves can be made while the active size is at least 4 before the final one on size 2 or 3; formally this yields the bound \(m-2\) by induction, with earlier termination allowed. Thus \(T(n,n-1)=0\) when \(n\ge3\), as previously recorded.

**Theorem.** For every \(n\ge5\),
\[
 nT(n,n-2)\ \le\ (n-1)T(n,n-3).
\]
The adjacent monotonicity at \(n=4\) also holds by the exact row \((1,17,6,0)\).

For \(n\ge5\), every depth-\(n-2\) permutation is initially a derangement, or the bound on smaller support makes that depth impossible. Its first move fixes exactly one new position: the next active size must be \(n-1\) to allow depth \(n-3\ge2\). Its standardized successor therefore lies in the set \(S_{n-1}\) of derangements of depth \(n-3\). Each \(s\in S_{n-1}\) has at most \(n-1\) such predecessors, as the unique newly fixed position \(t\in\{1,\ldots,n-1\}\) determines its insertion and the inverse rotation. On the other hand each \(s\) has exactly \(n\) extensions obtained by inserting one position that is fixed from the start. These extensions are pairwise distinct across \(s\) and the inserted position (recover the sole initial fixed point), and all have depth \(n-3\). Hence \(T(n,n-2)\le(n-1)|S_{n-1}|\) and \(T(n,n-3)\ge n|S_{n-1}|\), proving the result. This settles the last nontrivial adjacent comparison, not all of the suffix. In fact after the explicit small rows \(n\le4\), the exact suffix leaf is equivalent to its restriction \(t\le n-3\): an endpoint \(t=n-1\) has count zero; if \(t=n-2\) and \(j\le n-3\), replace it by \(t'=n-3\) with count at least as large and apply the restricted inequality, while \(j=t=n-2\) is tautological.

## Exact inverse for one new fixed point

For an old derangement \(\sigma\) on \(\{0,\ldots,m-1\}\), insert a fixed point at \(t\in\{1,\ldots,m\}\), using \(E_t(a)=a+[a\ge t]\) for every old source and image. Left-rotating the inserted permutation by \(t\) gives the unique predecessor associated to that pivot. It qualifies iff it is deranged. The contribution to the forbidden pivots of an old arrow \(j\mapsto a=\sigma(j)\) can be written exactly using \(s=(j-a)\bmod m\):
\[
\begin{array}{c|c}
  a=0 & \varnothing\\
  a\ne0,\ s<a & \{s\}\\
  a\ne0,\ s=a & \{s,s+1\}\\
  a\ne0,\ s>a & \{s+1\}.
\end{array}
\]
Indeed an arrow obstructs the inverse iff \(E_t(j)-E_t(a)\equiv t\pmod{m+1}\). If \(j>a\), its positive ordinary displacement \(s=j-a\) gets an extra 1 precisely for \(a<t\le j\), and the only possible pivots are \(s,s+1\). The case \(a=0\) rules both out; otherwise the displayed conditions result. If \(j<a\), its negative ordinary displacement is \(s-m\); it decreases by 1 precisely for \(j<t\le a\). Reducing mod \(m+1\) gives candidate pivots \(s+1,s\), with respectively the conditions \(s+1>a\) and \(s\le a\), giving the same table.

Let \(F_t\) be the number of arrows obstructing \(t\), and let \(B=|\{j:j\equiv2\sigma(j)\pmod m\}|\). The arrow to 0 contributes nothing and is not a double; every other arrow contributes one or two, with two exactly at \(s=a\). Thus \(\sum F_t=m-1+B\), and the exact number of valid pivots is
\[
 1-B+\sum_{t=1}^{m}\max(F_t-1,0).
\]
In particular a doubling-free derangement has at least one valid singleton predecessor. Another lower bound is \(m-|D|-\mathrm{runs}(D)\) when \(D=\{(j-\sigma(j))\bmod m\}\subset\{1,\ldots,m-1\}\): the forbidden set lies in \(D\cup(D+1)\), whose cardinality is \(|D|+\mathrm{runs}(D)\). This helps localize the failure of singleton extension. It is not a universal existence result: the size-5 derangement \((2,3,1,4,0)\) forbids every pivot, and a doubling-free state need not have a doubling-free predecessor.

## A symmetry limited to the longest possible class

For \(n\ge4\) write \(S_n\) for derangements of depth exactly \(n-2\); the argument does not presume that \(S_n\) is nonempty for all \(n\). For \(n\ge5\), every member removes a singleton on each step before size 4. Each such pivot is nonzero, so the distinguished position 0 is retained. Conjugation by \(J_n(i)=-i\bmod n\) carries a rotation by \(t\) to one by \(n-t\). It also commutes with the subsequent standardization after deleting exactly that singleton:
\[
 J_{m+1}(E_t(j))=E_{m+1-t}(J_m(j)).
\]
This follows by checking \(j=0\), \(0<j<t\), and \(j\ge t\). The size-4 class is the six derangements other than the three nonzero cyclic translations, and is invariant under \(J_4\). Induction now proves that \(J_n\) is a time-preserving involution on \(S_n\), with first-pivot histogram symmetric under \(t\leftrightarrow n-t\).

There are no fixed members for \(n\ge5\): in odd size a \(J_n\)-commuting derangement would have to fix its only \(J_n\)-fixed position, 0. In even size such a derangement must swap \(0,n/2\), so its first rotation fixes both and violates singleton deletion. Hence \(|S_n|\) is even for \(n\ge5\). This does **not** extend to arbitrary durations. For example the valid size-7 derangement \((1,4,6,5,3,2,0)\) has depth 4; its anchored reflection \((6,0,5,4,2,1,3)\) has depth 3. Neither is a counterexample to unimodality.

## Terminal types after two inverse insertions

At size four, the three nonzero cyclic translations sort in one move and the other six derangements sort in two. For each pair of inverse pivot ranks \((t,u)\) in \([1,4]\times[1,5]\), test those nine base states by the exact inverse above. The entries below are counts \((\text{one-move terminal},\text{two-move terminal})\); further inverse insertions can only filter this candidate list.

| \(t\backslash u\) | 1 | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|---:|
| 1 | (1,0) | (0,1) | (1,0) | (1,1) | (0,0) |
| 2 | (0,1) | (0,0) | (0,1) | (0,0) | (1,0) |
| 3 | (1,0) | (0,0) | (0,1) | (0,0) | (0,1) |
| 4 | (0,0) | (1,1) | (1,0) | (0,1) | (1,0) |

So every prescribed singleton schedule down to 4, for a size \(n\ge6\), determines **at most one** permutation of each terminal type. There are two mixed schedules at size six; they differ by anchored reflection, and each of the resulting pairs of candidates differs by a swap of two images. This swap structure persists when both survive the same further inverse pivot, since that pivot applies the same embeddings to images and reindexes sources by the same rotation. This is not a full-fast/slow pairing: already six viable size-six schedules admit only the slow terminal.

## Verification scope

- `TailAudit.py` compares literal sorting and independent support-standardized sorting for all permutations through \(n=8\); directly checks 133,496 old arrow contributions; then uses the exact inverse recurrence to obtain the deepest-column counts for \(n=4,\ldots,13\): \(6,6,8,10,14,30,74,200,576,1896\). The inverse range is not a full \(n\)-row sweep.
- `TailCore.lean` is the actual pinned Lean 4.33.1 Init-only replay of the complete 20-entry table and its base counts (two declarations, only `propext`, 5.145s). It neither formalizes the arbitrary-\(n\) inequality nor substitutes for an unmodified official stock checker.
- `TailAudit.log` records both actual successful exits. All-n statements above follow from the explicit paper identities, not from extending a bounded range.
