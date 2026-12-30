# A synchronized abstract eighth-row overflow after forced sixth and seventh compactness

dot/Wider, 2026-12-30. This is an exact *synthetic* obstruction to proving the full eight-row H1 conclusion from synchronized lower templates alone. It is not an actual center-two origin, not an original A006018 counterexample, and not a formal official stock result.

Take m=4, d=5, S=6, L=7, T=8. Retain precisely the first five FifthFamily templates from the previously verified abstract family (r=x mod12); sixth is the now-proved forced pure −6 if r<6 and +6 otherwise. The seventh theorem forces absence of length8 but permits different compact alternating phases. Let N,R be its residual neighbours:
    N(x)=x−5 if x≡0 mod12, else x+7;
    R(x)=x+5 if x≡7 mod12, else x−7.
Choose the following exact signed H7 displacement word on residues 0,…,71, repeat on all integers:
    [-7,-7,-7,7,-7,-7,-7,5,7,7,-7,7,-5,7,7,-7,-7,7,-7,7,-7,-7,7,7,-7,7,-7,7,7,-7,-7,5,-7,7,-7,-7,-5,7,7,7,-7,7,7,7,-7,-7,-7,7,-7,-7,-7,7,7,7,-7,7,7,7,-7,-7,-7,7,-7,-7,-7,7,7,7,-7,7,7,7]
This word was found by assigning compact phases to the six N paths (winding labels as in the earlier transport implementation), taking phase code 4 in that specific cut-representative label order. The table itself is the definitive independent specification, not the code number.

Let F be the complementary residual matching: F(x)=R(x) if H7(x)=N(x), otherwise F(x)=N(x). By direct verification over its period, H7 chooses these neighbours, H7 and F are involutions and legitimate compact companions. Seventh even-cut crossing count is six (at cut0 the edges [−7,0], [−6,1], [−5,2], [−3,4], [−2,5], [−1,6]). Thus this is a synchronized H7 phase, distinct from the clean-completion phase in EightFamilyContinuation.

After seventh the eighth can use only F(x) or newly permitted ±8 within radius8. Choose the periodic long-start set O with residues
    [9,10,14,15,16,19,20,21,25,26,36,41,51,56,66,71]
modulo72. Directly for every residue, O(F(x+8))=O(x) and O(x) implies ¬O(x−8), so O is a union of complete independent T8 strands, with T8(x)=F(x+8). Consequently the eighth displacement table is defined by H8(x)=x+8 on O, x−8 on O+8, otherwise F(x). Explicit signed displacements on the same 72 residues are:
    [-5,7,-8,-7,7,7,7,-8,-7,8,8,-7,-7,-7,8,8,8,-8,-8,8,8,8,-8,-8,-8,8,8,-8,-8,-8,7,7,7,-8,-8,7,8,-7,-7,-7,7,8,-7,5,-8,7,7,-7,-5,-8,7,8,-7,-7,7,5,8,-7,7,-8,-5,-7,7,7,-8,-7,8,5,7,-7,-7,8]

This matches the previously studied one-hole transport construction; for transparency there is no reliance on graph completeness or a hash claim for the mathematics of this example. The companion exact script H8SyntheticObstruction.js independently evaluates both complete physical mates and projected first-free bit transitions across the entire 72-column joint period:
1. Verify H7=N or R, F involutive, O transport invariance and independence, every one of the eight full table maps involutive/noncolliding with lower rows and respecting the stated individual width.
2. Start from actual table-derived pending endpoint sets (future target side) at cut0. For every open, explicitly test all smaller allowed physical candidates in [x−8,y) using the absolute mate's prior use, then independently select the least nonnegative free by ordinary absolute-set mex; for every close match the prescribed pending occupancy. Verify exact future pending set after each step.
3. Independently build starting bit masks from earlier origin sites and run the least-zero bit recurrence for the same projected grid, compare every gap, synchronized popcount and state return. The signed displacement digest from the two passes is identical.
4. At cut0 the row masks are (0,15,10,20,0,63,119,141), crossing counts (0,4,2,2,0,6,6,4), all even. Every row has 36 forward births in the joint return. H7 and H8 each have least period72, so full period72. At exactly the 16 listed O residues H8 emits +8, indefinitely with period72, whereas all first seven rows remain within the final target L=7.

The actual executable log is JS_EXIT=0, source SHA256 ea50856e802237315b5f871a0df5563b464e98fb62d0923ec3848449a2567b25; reproduce node H8SyntheticObstruction.js. This script's first draft stopped exclusively at an ordered-array comparison of identical returned sets (iteration order differed); sorted set comparison was corrected and the final exact source completed all checks. The final output digest is 39540e8d4f8042d93af7bb3a0be24d1b4b27b34fe83e3b5c870e7a89cfcf9713.

Thus the very same five-row lower family admits both a full clean synchronized extension (earlier explicit H7/H8) and an alternative synchronized branch with eighth overflow, even after H6 and H7 compactness have been forced. It isolates a genuine missing ingredient: the actual original history may select a restricted compact seventh phase that cannot be inferred from the synchronized periodic geometry alone. No claim that this specific abstract lower family or its alternative seventh phase is actually origin-reachable, and no extra real-width count.
