# A259544 conditional cutoff: exact integer extension through 136, checked break at 137

Given a positive legal eight-point set, write F(K) for the smallest maximum attainable among sets having at least one seven-point subset of span ≤K. Legal means that all different nonempty subsets, including overlapping pairs, have distinct averages.

**Result of this bounded computation:** F(K)=215 for 74≤K≤136. At K=137, the positive legal set [1,3,9,13,33,133,138,198] has initial seven span 137 and maximum 198, so F(137)≤198<215. Thus **136 is exactly the largest cutoff at which F(K)=215**. The global unrestricted minimum is a separate problem/value, and F(137)=198 is not asserted. The numerical negative coverage is not Lean-certified in full and no official acceptance or priority is asserted.

## Reproduction and evidence

The shared frozen Pareto126 package already provided exhaustive exact data for seven spans ≤126: 3,024,447 K4 candidate states, 477,106 full-legal oriented normalized seven sets, 502,749,700 additional mean-key probes, one right-append success at span 214 with seven span 74. See its README, source and hashes.

The incremental program here covers precisely seven spans 127–136. Run `node A259544-Breakpoint136-increment.js > increment.json` and compare to `A259544-Breakpoint136-exact-increment.json`. It begins by checking only the low-cardinality necessary constraints; full legality then uses integer mean keys and all nonempty subset sizes. Adding a right endpoint checks the new subsets, keeping all older keys. All seven spans in the increment are exhausted (median anchor d=3,…,68). It found 5,395,829 K4-pass states, 1,154,524 exact normalized legal 7 supports, 999,652,640 append key probes, and zero new 8 extensions of span ≤214. The two packages are disjoint by span and sum to 8,420,276 K4 candidate states, 1,631,630 exact normal seven sets, and 1,502,402,340 append probes. Total right-extension winners at span ≤214 remain one.

If a legal 8 contains any short seven (not necessarily consecutive) then an end deletion is at least as short, and reflection puts that deletion first. This is the strict Lean Endpoint lemma in the base package; it connects the right-append search to arbitrary seven-subset containment. The original sharp 215 witness was already proved in #164. The new witness at 137 is independently kernel-checked, naming every 255 means through the verified compact mean key and Good criterion, EXIT0, standard axioms only. Its normalized coordinates are [0,2,8,12,32,132,137,197].

The new scope is the exact critical cutoff replacing the prior covered short ceiling 76 (personal #164), not the known global 169 or the previous exact 7 minimum. Positive witnesses and the mathematical port are strict Lean, the exhaustive scanning is exact integer JS, and no claim here promotes the official 7–8 conjunct to complete.

## Incremental frozen SHA-256

30c4c821b566bdb07dda31f4afb92ad5e048f03d9b915afa9f27c15b1fccdbf2 A259544-Breakpoint136-increment.js 4919
d580a1a5f89c4a5c2e0e904370ff3f8d01fa018327d65cabb29673efd4535bb3 A259544-Breakpoint136-exact-increment.json 346
9fbe6f8f5c0a0007174786b75f3f12b39266b9ea5d937a7f28d47e35d5a57a38 A259544-Breakpoint136-replay.log 741
6773b9907aff290cc9939d869d82ab99126ef3a2d8e5c6a0dccc556d70270762 A259544-Breakpoint136-witness137.lean 3804
a65affa8906c2050772728fc37cd9b574e48142d7d7d95aeb2d3acb9f09118d0 A259544-Breakpoint136-witness137.log 766

Root independent exact increment replay: EXIT0, 45.1864 s, peak RSS 193716224 B, byte-exact JSON SHA256 d580a1a5f89c4a5c2e0e904370ff3f8d01fa018327d65cabb29673efd4535bb3. Root strict witness 5/5, 1.48219 s, standard-only, exact receipt. Together with prior independently replayed Pareto126 and endpoint theorem, the critical cutoff 136 is computationally established. Full negative census is still not a Lean theorem. This is an extension of the same scope, not a second original completion.
