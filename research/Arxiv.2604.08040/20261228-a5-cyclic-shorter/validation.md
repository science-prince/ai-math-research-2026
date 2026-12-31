# Wider #101 — A5 cyclic subgroup count
Status checked 2026-12-28, approximately 21:43 Beijing. No submissions, no remote compute retries.

Official exact target: https://lefttosolve.com/p/Arxiv.2604.08040.cyc_alternatingGroup_five
Official current main: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Arxiv.2604.08040.cyc_alternatingGroup_five.lean
Original reference: https://arxiv.org/html/2604.08040v1 , Lemma 2.2 and Conjecture 5.5. It defines cyc as the number of cyclic subgroups and gives the order/totient counting identity; the A5 formula is the Lean catalogue's concrete sharpness test, not a new proof of the general conjecture. Exact Lean theorem says cyc (alternatingGroup (Fin 5)) = 32, and has category test. The live catalogue marks warm-up proved; ldy985 retains first proof credit. The current shorter proof is credited to science-prince and retains comments crediting ldy985 and givanse. Connected GitHub exact PR read: Starswift #187837 is open and unmerged; its 521-character proposal is already longer than current 511: https://github.com/lefttosolve2/open-math-agents/pull/187837. No newer submission was surfaced by the exact-title search. Official shortening instructions: https://lefttosolve.com/join.txt; main-based exact-file edit, >=5% and >=20 counted characters off, preserve prior credit. Here ceiling 485.

V478 uses the identical enumeration of 32 distinct finite power sets by the lcm of cycle lengths (and the same exact target and final simp) as main. Both injective set-cardinality rewrites use the already proved Mathlib lemma Set.InjOn.ncard_image directly, with SetLike.coe_injective.injOn and Finset.coe_injective.injOn. Lean congr 1 reduces equality of the two cardinalities of images to equality of the image sets. V481 is identical except the more explicit original change form. Candidate V478 saves 33/511 = 6.46%; V481 saves 30/511 = 5.87%. Neither adds a theorem assumption, weakens the theorem, or relabels the first contributors. On exact candidate bytes, recovered official prooflen.py blob 9831b8e4970754a481762df718d2477f6720abf1 reported "shorter 478 511" and "shorter 481 511", respectively, EXIT0 each. Recovered official lint.py blob 0b4b429aaa70dccf629d6c7b668659c8b2b2b995 --code EXIT0 ("ok":true) each; not full stock checker.

Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, --trust=0 -DwarningAsError=true, native stdin:
- Transport mirror is a theorem parameterized by a vocabulary model matching the cardinality API. It checks both replacement rw terms, the shorthand change with placeholders, and congr 1 on the same abstract goal shape; then proves extensionality by cases instead of Mathlib-specific simp. EXIT0, 2.446 seconds wall (shell time), axiom audit [propext, Quot.sound].
- Independent finite census uses explicit list permutations on 0..4, inversion parity, and sorted, deduplicated encoded powers. EXIT0, 9.090 seconds wall. It confirms 120 distinct permutation codes, 60 even codes, periods from 1/2/3/5, and 32 distinct cyclic power-code sets, of sizes 1/2/3/5 in counts 1/15/10/6. First three declarations have no axioms; other three [propext]. This proves the finite census in the explicit representation, not a complete stock A5 bridge. Elementary check: 15 double transpositions from 5 fixed points x 3 pairings; 20 three-cycles and 24 five-cycles give 10 and 6 subgroups because cyclic groups of prime order p have p-1 nonidentity generators.
- Exact V478 strict local probe blocked on line 1, "unknown module prefix 'FormalConjectures'"; EXIT1, no stock theorem test, no axiom audit of OMA.solution. The installed source pins are FormalConjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; no built dependencies are present in the accessible environment. Do not count either variant as a completed Lean proof or official submission until exact pinned full Lean and official checker pass. Once permitted compute is restored, verify V478 first, append audit only to disposable verifying input (not counted submission), use V481 only if dot notation in change unexpectedly fails, and recheck latest main before submission.

Byte counts, SHA256, Git blob hashes:
```
baseline
821
91debd9e65cbca5599e302c75639a3091c34ec99f7942e47c41329d7c31f2fdc  -
3c52f45b28edd4093d4a55d3ecfffe67cae32e8a
candidate478
781
3b6e90f60cd3621343ffa10b97707dd8db81a791d58633b5c8cd7271ac4cd34c  -
8b46904002ecc1aa0bd141ff4765af8256baca50
candidate481
785
53bfc7699e2a7c8777ff1dc411da031e57b605c841ec0a26269f1af3555655b6  -
86699943b110a72087cd6a6c0710777c3889f130
transport
3829
ed2b8b16669898cfaee703e5a08dc35d51c2d3d2640ec0242c77c0317988f0f4  -
3bbb0d48ebf887335f6729ed90dba9c3663ddcf9
census
1906
8f455beb955e1d7b93751b03299dfe8f354d2e2d80889bc2cbc2ca66de5e4eaa  -
e4f5bdb0723db4266dea71fb592c1fa8501212da
```

Files: Baseline.lean, V478.lean, V481.lean, Transport.lean, Census.lean.
Native log evidence:

```
'WiderA5Transport.revisedTransport' depends on axioms: [propext, Quot.sound]

real	0m2.446s
user	0m1.676s
sys	0m0.900s
'WiderA5Census.allPermutationsCount' does not depend on any axioms
'WiderA5Census.encodingDistinct' does not depend on any axioms
'WiderA5Census.a5Count' does not depend on any axioms
'WiderA5Census.evenPeriods' depends on axioms: [propext]
'WiderA5Census.cyclicCount' depends on axioms: [propext]
'WiderA5Census.bySizes' depends on axioms: [propext]

real	0m9.090s
user	0m8.203s
sys	0m0.986s
```
