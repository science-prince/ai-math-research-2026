# A033188: Prime-gap miss sets and their rigidity

**Status:** scoped computational, mathematical and Lean research; not a full solution of A033188 or its official H1 or H2. The 10,000,000 cutoff is exact external integer computation, not a Lean-kernel census. The unbounded one-prime classification is now also fully kernel-checked in FullClassifier.lean: root strict exit 0, 30 audited theorems standard-only. GapCore.lean separately passed its 11 audits. The finite 10M atlas remains mathematical and exact external arithmetic.

## Sources and relationship to existing work

A033188 is David W. Wilson's least-step conjecture: for each length n >= 8, the least positive difference of an all-prime arithmetic progression of length n equals the product of all primes <= n.
- Original sequence and conjecture: https://oeis.org/A033188
- Current official problem: https://lefttosolve.com/p/oeis-a033188
- Merged reduction and certified p <= 97: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a033188.R1.lean (blob 848fb63a9328cf75404fb9ef086f8e617bea944a). H1 is prescribed-difference prime tuple existence. H2 is absence of an all-prime p-term progression starting at prime p > 97 with step (p-1)# times a multiplier 1 <= k < p.
- https://github.com/lefttosolve2/open-math-agents/pull/220068, @sunidhiashtekar, head 314f83b94268cbece89570fe9909d756a9ba42ab when inspected. Credits: prior miss-complement reduction and bound through p <= 199; it was not canonical H2 code. This work does not claim priority for that idea.

## 1. Exact miss set of a subsequent prime

Write P = (p-1)#. Let q > p be prime; then q does not divide P. Put D = q-p and take the unique representatives B, c in [1,q-1] of -p/P and p/P mod q. For 1 <= k < p the unique index i in [0,q-1] with q dividing p+iPk is i = B/k mod q, and it is nonzero. A miss among indices 0 through p-1 is equivalent to i >= p, or s = q-i in [1,D]. Equivalently the miss set is
  { (c/s mod q) : 1 <= s <= D, 1 <= (c/s mod q) < p }.
Thus the sieve covers all k precisely when c/s >= p for every s <= D, i.e. when B/s lies in [1,D] for every s <= D. All quotients here are finite-field division with the indicated representatives.

The relation is exact for any positive multiplier with residue k mod q nonzero; to compute the full residue period for unrestricted k, add residue zero to the miss set, since q then divides none of the p terms. Each observed hit is a proper divisor if q < p+P. The atlas enforces q < 2p-1: all primes <= p-1 divide P, so any prime factor of P+1 exceeds p-1, proving P >= p-1. Thus q < p+P, and i >= 1 ensures p+iPk > q.

If D*D < q, the non-missed offsets are exactly the s dividing B with B/s <= D; this is the integer-product rectangle, not an extra distribution assumption. This size condition is not needed below.

## 2. Complete inversion-stable interval classification (mathematical proof)

For an odd prime q and 1 <= D <= q-2, let S_D = {1,...,D} inside the nonzero residues. Fix a nonzero B mod q. Let H = min(D,q-1-D). Then B/s lies in S_D for every s in S_D if and only if exactly one of the following holds:
- H=1 and B=1;
- H=2 and B=2;
- q=7, H=3 and B=2;
- q=11, H=5 and B=4.
Values of B are least positive representatives. The degenerate interval D=0 is empty and D=q-1 is the entire nonzero residue group.

**Complement shrink.** I(s) = B/s is an involutive bijection of the nonzero residues. If it maps S_D into itself, finiteness makes this equality, hence it fixes the complement setwise. Since I(-s) = -I(s), it also fixes the reflection of that complement, namely S_(q-1-D). Every step is reversible. Reduce to S_H with 2H < q.

**Halving.** Suppose 2 <= H and S_H is fixed. For 1 <= x <= floor(H/2), put y=I(x) in S_H. Since 2x lies in S_H, the least positive representative of I(2x) is the modular half of y and also lies in S_H. If y is odd, this half has representative (q+y)/2 > H, impossible. Hence y is even, B is even by x=1, and I(2x) is the ordinary integer y/2 <= floor(H/2). Therefore the parameters (H,B) halve to (floor(H/2), B/2), with q unchanged. Equivalently, write the witnesses for x and 2x as v,u; since 2u<q, cancellation gives v=2u. The witness b for s=2 satisfies 2b=B, and cancellation of 2 gives (x*u)%q=b. This proves the same claim with natural-number residues.

**Symbolic bases, with q unbounded.** Evaluating s=1 gives 1<=B<=H, so H=1 forces B=1 and H=2 forces B=2 by evenness. Both suffice. For H=3, B=2; the s=3 row requires q to divide one of 1,4,7. With q>=7, only q=7 works. The three witnesses t for s=1,2,3 are 2,1,3.
For H=4, q>=11. For B=2 the s=4 row gives the differences 2,6,10,14, none divisible by a prime q>=11. For B=4 use s=3: the differences -1,2,5,8 cannot work.
For H=5, q>=11. With B=2, the s=5 row has differences 3,8,13,18,23, allowing only q=13 or 23. At q=13 the s=4 row is impossible, and at q=23 the s=3 row is impossible. With B=4, the s=5 row gives 1,6,11,16,21, hence q=11 only; the five witnesses for s=1...5 are 4,2,5,1,3. These exclusions bound q by exact nonzero differences, not an empirical finite test. The revised Lean derives the possible quotients 0,1,2 instead of using a large decidability table.

**No parent.** If H>=6, repeatedly halve until H reaches 3, 4 or 5. The only surviving bases have (q,H)=(7,3) or (11,5), each already at the maximum half-length (q-1)/2. The original, strictly larger half-interval violates 2H<q. Thus no larger H works.

**Application.** For prime p>=13, any prime q>p and any P not divisible by q, one q detects a divisor for every 1<=k<p if and only if q=p+2 and P=1 mod q. In fact H=min(q-p,p-1); p-1>=12, q-p is positive even, and the exceptional small q are excluded. Hence H=2 means q-p=2 and B=2. Since B=-p/P=2/P mod q, this is precisely P=1 mod q. Conversely the twin with that residue satisfies the classification. In the actual primorial case, the witnessed divisor is proper in the twin case. This determines single-prime coverage at all gaps, not just below sqrt(q), but does not prove two or three primes always suffice.

## 3. Exact inputs, proof of replay and outcomes

Run Node without additional packages:
  node atlas.js 10000000 tree
  node atlas.js 10000000 blocked
  node atlas.js 1000000 integer
  node atlas.js 1000000 tree

The sieve enumerates all primes, and only the at-most-D exact missing k need enumeration per q. In tree mode, if a node stores product A*B and its left prefix has residue r, its two child prefixes are r mod A and r*A mod B. Integer mode instead directly streams the growing BigInt primorial, and blocked mode carries its residue through independent products of 512 successive primes. In the tree/blocked versions the prefix at q equals P times the product of the few primes p through the predecessor of q; the code accounts modulo q for these known intervening factors when recovering c=p/P. All small modular products are below (limit+2000)^2 < 2^53; BigInt is used for the primorial tree and block products. Tree mode intersects explicit miss sets; blocked mode filters by an independently oriented inverse-index calculation after first q. Termination with an empty intersection proves every eligible k has a proper factor.

All 664,554 p entries for 101 <= p <= 9,999,991 represent 3,203,324,328,742 eligible p,k cases. The first two successive primes suffice for 664,303 p, a third is needed for 251, and none need four. No first successor suffices alone. Largest gap between p and its last required witness prime: 200. Total first-successor misses across all p: 9,999,755, at most 154 for any p. The two independent runs matched the full per-p row digest:
  026b271de9911de833800b7ec55678a8040f2dad226296038f413378124c1349
The row digest hashes fixed little-endian fields p, last q, offset, number left before last q, least such k, first-successor gap and first successor. It is not a substitute for proof/replay.

At p=113 the first two q=127 and 131 both miss k=62, with roots i=118,121; q=137 hits at i=16. The residues of P modulo these q are 81,8,63. This supplies a concrete obstruction to "the first two successors always suffice" and a strict Lean certificate at that row. The final p needing a third through the cutoff was 9,936,209, with residual k=8,240,185 struck by q=9,936,263. Combining the finite verification with the official forced-difference/starting-point lemmas and its p<=97 certificate proves that any all-prime progression of length 8 <= n <= 10,000,000 has difference at least n#. It does not produce a progression of that difference.

### Extended multiplier frontier, not part of official H2
  node crt-forward.js 100000 tree
  node crt-reverse.js 100000 blocked

For each tested p, compute the least positive k with p not dividing k that misses all three q, without requiring k<p. For each q the possible residues are 0 and c/s (s=1...q-p). Enumerate their Cartesian product, then use CRT with period Q=q1*q2*q3. The least positive lift of a combination is its representative in [1,Q]; if divisible by p, add Q once, since p does not divide Q. All values through 2Q in these runs are safe integers. Independent forward/reversed CRT and distinct primorial prefix computations agree on 9,567 p and 127,640,601 residue triples, digest:
  1de857afc7b7689efa4e01307c4f2ac648f652481147bd7a77d4021a74b00549
No minimum is smaller than p, 2,255 are below p^2 and all 9,567 are below p^3. Example p=10463 has first miss k=11918 with residues (1441,1431,1419) and Q=1153549267201. At p=113 the least extended miss is k=137. Such cases miss only the selected prime tests, not all potential factors.

## 4. Genuine unbounded obstacles

The prescribed-step H1 needs an all-prime realization of the admissible tuple. Green–Tao gives a freely chosen step, not this one. H2's verified q-by-q miss sets are thin, but universal exclusion of their intersection requires joint information about the actual primorial residues. They cannot be treated as independent. For any finite set of witness primes q>p and any eligible k, CRT can arrange P'=P*u with P'*k=p mod q simultaneously; then all root indices equal q-1, outside the p-term range. One may take u to be a large prime in the CRT class by Dirichlet, so P' is still squarefree and divisible by every prime below p. This is not a counterexample for the actual primorial; it identifies why neither squarefreeness nor small-prime divisibility alone excludes these intersections. No global solution or eligible official PR is claimed.

## 5. Lean verification

GapCore.lean completed in pinned Lean 4.33.1 with:
  lean --trust=0 --threads=1 --memory=900 -DwarningAsError=true --stdin < GapCore.lean
Exit 0, all 11 printed audits use only standard Lean axioms. OnePrimeClassification.CANDIDATE.lean is experimental. Do not present it as validated or include it as checked release source until independently compiled. Its corrected modular arithmetic uses only core Init, includes an explicit exact multiplier-miss iff, and does not use sorry/native_decide. The previous run logs and the division-bounds correction note are included separately.

## Root independent verification (Dec 24, 18:52 Beijing)

Root reran both 10M atlas methods, both CRT directions, and the small exhaustive classifier. All non-timing fields equal the frozen child result; atlas SHA digest 026b271de9911de833800b7ec55678a8040f2dad226296038f413378124c1349, CRT digest 1de857afc7b7689efa4e01307c4f2ac648f652481147bd7a77d4021a74b00549. The sole final Lean candidate elaboration error was a reversed disequality: use `fun h => h1 h.symm` explicitly in tinyQuotient. Corrected FullClassifier.lean SHA256 64fdbf91215fefedaf0f7d61f65339283ef01745941faf51b551d0cb3c25141d, actual pinned Lean 4.33.1 trust0 threads1 memory2400 exit0; all 30 reports standard axioms only. The universal one-prime criterion is formally proved using the standard divisor-based PrimeShape predicate. No official stock claim for the full H2 or the 10M atlas.
