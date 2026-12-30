# Forced sixth row after the exact synthetic FifthFamily lower tail

dot/Wider, 2026-12-30. A general conditional convergence theorem for every m=4k≥4, not just a finite-mask observation. It strengthens the earlier existential EightFamilyContinuation: if a genuine/projected history has the exact first-five FifthFamily pattern eventually, any synchronized sixth row is eventually the explicit pure ±S matching. It does not prove the first five pattern is reached from the original array, nor constrain arbitrary lower mixed Type B.

Set d=m+1, S=m+2, L=S+1, T=S+2, and r=x mod 2S. The first five matching formulas are exactly those in EightFamilyContinuation. They all have radius≤L eventually, including the fifth length-L births. For the literal array, apply the already merged parent free_edge with radius T, row t+5 (t=2m−1) and a common late lower cutoff. Its lower bound and involution give eventual absolute radius≤T, exactly as in FifthMenuBridge. The preceding formulas and saturated inner band give the only nonnegative *new-birth* options through T:
    r=0: {T};
    1≤r<S: {L,T};
    r=S+1: {d,S,L,T};
    other S≤r<2S: {S,L,T}.
These follow from the prior verified short-neighbour table; +T is permitted since prior rows have radius≤L. For an existing sixth pending mask, bit0 means a close; otherwise the projected mex rule chooses the first listed gap not pending. At a sufficiently late cut, after all pre-maturity edges have closed, every pending endpoint has relative coordinate 0,…,T−1. This is also a self-contained abstract projected model for any initial such mask. Synchronization at an even cut gives even popcount.

## Half-block exact carry and count formulas

Start at r=S, an even cut, where the explicit clean H6 reference has no pending edges. Let B⊂{0,…,S+1} be the actual pending indices. Define h=|B∩{S,S+1}| (≤2), b=|B∩[0,S−1]|, p=h+b. Write b_i for the Boolean at index i<S. Process S columns r=S+i (i=0,…,S−1) through the cut r=0 of the next block; call its mask A. In this half every new forward birth lands at physical offset ≥S from the first cut (even the exceptional i=1,d=S−1 lands exactly S), so low B bits are precisely the closures, and no new birth closes inside this half. The high B bits survive into A, at its target indices 0 and/or 1. Each low-bit zero places a new endpoint in A: for i=0 target choices 0,1,2; for i=1 target choices 0,1,2,3; for i≥2 target choices i,i+1,i+2. In each case choose the first not already occupied. The four choices at i=1 correspond exactly to d,S,L,T.

The exact number of A bits is S−b+h. Its high count h_A=|A∩{S,S+1}| is computed by a simple carry. After the first two placements (including closures), any occupied target indices≥2 form a contiguous initial segment starting at 2, of length c=max(0,h−b_0−b_1). Here is the complete small carry table, with columns (b_0,b_1)=(0,0),(0,1),(1,0),(1,1):
    high B neither 0 nor 1 occupied (h=0):   0,0,0,0.
    high B only target 0 occupied (h=1):      1,0,0,0.
    high B only target 1 occupied (h=1):      1,0,0,0.
    high B both targets 0,1 occupied (h=2):   2,1,1,0.
For clarity the entries count occupied target indices≥2: from the initial occupied subset of {0,1}, i=0 (if open) fills first available 0,1,2 and i=1 (if open) fills first available 0,1,2,3. No placement creates a hole between 2 and another occupied index≥2. This table verifies all sixteen Boolean cases, not an empirical assumption.

At every subsequent i≥2, the already occupied target indices≥i are a contiguous prefix [i,i+c), with c≤2. A closure (b_i=1) creates no new target and reduces c to max(0,c−1) for the next i; an open places at i+c (allowed since c≤2), leaving the carry c unchanged at the next index. Thus the final h_A=max(0,h−b), and A's two high slots, when occupied, are an initial prefix of {S,S+1}.

Next process the closing half, r=0,…,S−1, giving the next r=S mask B'. Again no newly born edge closes during the half (the only gap choices are T or L,T, both >S). So A's low-bit zeros generate one new pending bit each, and its high bits survive. Consequently
    |B'| = S − (|A|−h_A) + h_A
         = b − h + 2h_A = b+h−2 min(h,b).
These are integer equalities, despite the potentially negative intermediate b−h. In particular the population p never increases, and decreases strictly by at least two whenever both h>0 and b>0.

## Nonempty low-only masks move to the high slots

If h=0, the preceding parking phase produces no high A bits. Its low holes (unoccupied target indices in A) are exactly the low B bit set, except if b_0=1 and b_1=0, in which case the hole at 0 is moved to 1 (the i=1 opening fills its earlier permitted target 0). This follows directly from the i=0/1 choices: without initial high bits, if both open they fill 0,1 in order; if both close both stay empty; if only i=0 opens it fills 0; if only i=1 opens it fills 0. Every i≥2 open then takes i, closure leaves i empty.

During the following closing half, every low A hole r generates a new B' bit at r+1 when the length-L option is used, or r+2 when length T is used. In particular the exceptional r=0 can only use T. No old A high bits survive when h=0. Thus for a nonempty low-only B, its population is preserved but the least occupied index strictly increases. It cannot stay low-only forever.

For the remaining exceptional case of a positive even population that has high bits but no low bits, necessarily h=2 and b=0 (there are only two high slots). Then the parking phase fills every target in A (no closures, both initial high bits), and the closing phase closes all S low sites, producing B'={0,1}. From this mask the next parking phase has holes {0,1}; in the closing phase r=0 must use T, and r=1 must also use T since its L target is already taken, so the next B'={2,3}. For consecutive masks {i,i+1} with 2≤i≤S−2, the holes are precisely {i,i+1}, all leading sites are occupied, and both holes use L, so the next set is {i+1,i+2}. Thus it reaches {S−1,S}, a mixed high/low case with strict population drop to zero. This argument uses S≥6, which holds for m=4k≥4.

Every synchronized even nonempty B therefore eventually has a strict decrease, and after finitely many rounds reaches B=∅. The transition from that empty mask is the explicit clean H6 pattern: parking half fills all low target slots 0,…,S−1, closing half closes all of them, returning B=∅. Hence from every even mask of the full width T eventually the sixth is exactly x−S on r<S and x+S on r≥S. In particular no persistent +T overflow survives. This gives genuine tail forcing conditional on the exact lower five family, not a global H1 conclusion or assumption of an initial canonical sixth seed.

## Checks

FifthFamilyH6Census.js checks all full-width masks (even and odd) at m=4,8,12 by direct bit transitions, verifies the exact count/carry and low-only map formulas, and confirms convergence of every even mask. The 128/2,048/32,768 even masks have maximum block distance 6/10/14 in the three tests (these observed sharp values are not proved above). SHA256 c22eb08e1bb849544a8b374b12c8ad2866d7404e677aaff1260adc753e3dd6b3, actual JS_EXIT=0. Reproduce node FifthFamilyH6Census.js. These are abstract test cases, not an increased actual-origin width count. The general proof is the parking/carry and monotonic population argument, independent of the sample range. No official stock Lean integration.
