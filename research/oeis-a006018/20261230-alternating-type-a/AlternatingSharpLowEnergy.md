# Sharp derived-energy overflowing eight-row family for every odd k

dot/Wider, 2026-12-30. General explicit synthetic obstruction. In particular k=1 (m=4) has synchronized abstract periodic E=2 and earliest overflow at the sixth exterior row, not the last. This refutes a universal inference from low derived energy to “only the eighth can overflow.” No claim of actual center-two origin, true A006018 counterexample, or original proof.

Let m=4k, d=m+1, S=m+2, L=m+3, T=m+4. Take the max alternating abstract first-six template from AlternatingMaxSixthOverflow:
    H1,H2 complementary pure ±m (H1 opens first m sites mod2m);
    H3 +d at even x, −d at odd x;
    H4 gaps [S,S,−S,−S] by residue r=x mod4;
    H5 gaps [L,d,−d,−L] by r;
    H6 opens +T on the first length-T half-block mod2T, closes −T on the second.
These six are synchronized for all k and literally greedy, with sixth persistent overflow T>L. In the same max selected first-five geometry, let the auxiliary compact matching M0 be the complementary pure S matching to fourth, with gaps [−S,−S,S,S] by r. The earlier cubic residual theorem established that M0 is always an allowed greedy compact matching relative to first5. The remaining odd graph is oriented by M(x)=x−d if r=0, x+L otherwise, with inverse R_M(x)=x+d if r=3, x−L otherwise.

## Explicit seventh and eighth

Let a=x mod2T. Define the seventh displacement table
    a<T:    r=0,1,2,3 ↦ (−L,−L,−L,+d);
    a≥T:    r=0,1,2,3 ↦ (−d,+L,+L,+L).
Define eighth H8=M0, independent of a. Both are fixed-point-free involutions. For seventh, a positive +d starts at r3 in the first half, so its target is r0 in the second (since d=T−3 and x≥first-half start+3), with the prescribed −d reverse. A positive +L starts at r1,2,3 in the second half, with target respectively r0,1,2 in the next first half: L=T−1 and x≥second-half start+1, so y is in the next first half. There the prescribed negative −L reverses. These cover exactly all negative options, either directly by residue or by reversing the displayed positive pairing (the negative r0 in the second half corresponds to one earlier +d). Equivalently H7 is an alternating matching of the M paths, since it always selects M or R_M and is involutive. H8 pure S involution is immediate since S≡2 mod4. Both stay within L and are disjoint from first5, as M/R_M and M0 are separate residual choices; H6 uses only ±T outside L and hence cannot occupy either.

## Full greedy checks of the seventh and eighth

Earlier rows already occupy every offset within m−1. At each column the remaining inside-L choices before H6 were {M0(x),M(x),R_M(x)}. H6 uses only ±T, so does not remove any of these three; any newly available positive choice outside L is larger than the prescribed open target for H7/H8, and values farther in the negative direction than their radius are already used. H7's fresh openings are exactly the first-half r3 and second-half r1,2,3:

- First-half r3: available compact candidates are +d,+S,+L, so its +d is least, with no smaller negative interior candidate.
- Second-half r1: chosen +L; smaller interior candidates are −S and −L. For y=x−S, y lies in the first half of the same 2T block at r3 (write x=block start+T+u, u≡1 mod4, 1≤u≤T−3, giving y=block start+u+2<T). Then H7(y)=y+d=x−1<x. For the −L candidate y=x−L, bound L gives H7(y)≤x; equality would contradict involution and the chosen +L at x. So it too is unavailable.
- Second-half r2: chosen +L; the smaller +S target y=x+S lies in next first half at r0 (write x=block start+T+u with u≡2 mod4). There H7(y)=y−L=x−1<x. The −L negative candidate is unavailable by the same radius/involution reasoning.
- Second-half r3: chosen +L; smaller +d and +S targets are in next first half at respective residues0,1. Both have H7 mate at y−L, which equals x−2 or x−1, respectively, strictly earlier. No smaller negative interior candidate at r3.

All other seventh sites close, and no exterior negative slot can be free at an actual new opening because of the displacement bound. Thus the full literal greedy test holds. For eighth, H8=M0 was already proved greedy relative to the first five alone; adding H6±T and H7's distinct M/R_M edges only removes additional candidates and leaves M0 allowed. Fewer legal candidates cannot make its chosen least available mate invalid. No claim of a unique remaining inside-L slot is needed (H6 lies outside L).

## Synchronization and precise plateau energy

The first six cut0 crossing counts from the prior negative family are (0,m,m/2,m/2,m/2,0). Seventh positive sites crossing cut0 are exactly those of residues1,2,3 in the immediately preceding second half-block, with +L; there are 3T/4=3(k+1) such sites. The preceding first-half r3 +d births cannot reach cut0. Eighth has the 2(k+1) negative sites of residues2,3 in [−S,0) opening +S across the cut. Thus for odd k every row has an even count, guaranteeing synchronization at all subsequent cuts (each involution toggles crossing parity at every vertex). For even k this specific seventh phase has odd crossing count and is NOT a synchronized example. All eight maps have the joint period P=lcm(2m,2T)=mT/2, so their pending profiles are periodic.

At cut0 H6 has no pending endpoints, H7 pending targets are residues0,1,2 in [0,L), H8 those of residues0,1 in [0,S). The first-five profile is given by their lengths and residue formulas: first2 contribute one at every g<m, H3 contributes one at odd g<d, H4 one at residues2,3 with g<S, and H5 one at residue2 with g<d or residue3 with g<L. Compare the full eight-row derived profile against the stable f_g=4 for g<m and L−g for m≤g≤L. For g<m the total counts in residues0,1,2,3 are respectively 3,4,4,4. At g=m the total is 2 versus f_m=3. At g=m+1,m+2,L the counts are respectively 2,1,0, exactly stable; all farther slots are zero. Therefore the error vector at cut0 is precisely −1 at g=0,4,…,m, and zero elsewhere, so E=k+1. The general L1 theorem implies this energy cannot increase between cuts; periodicity forces it to remain exactly k+1 at every cut of the joint cycle.

This attains the natural lower bound for an extension of these fixed first-six values: at the end of any H6 opening block X≡0 mod4, every offset g<m with r=3 has five pending contributions from first6 (one first2 crossing length m, plus H3 odd close, H4 S close, H5 L close, H6 T close), exceeding stable 4 by one at k sites. At g=L there is also an H6 pending endpoint while f_L=0. Later rows can only add pending counts. Hence any extension with this first-six tail has some cut with E≥k+1; synchronization forces E even, so in general at least 2 ceil((k+1)/2). For odd k the synchronous explicit all-eight extension above attains k+1 at every cut, sharp for this family. Do not generalize this lower bound to arbitrary overflow plateaus.

At k=1, m=4, the exact even cut0 masks are (0,15,10,12,12,0,119,51), full P=16. Energy=2 and only the sixth exceeds L=7, making eight +8 births per period. The table generalizes that previously identified exact small counterexample. Synchronized low energy by itself is therefore insufficient even to restrict overflow to the last row in the original 8-row abstract parameter family.

## Actual table/bit diagnostic

AlternatingSharpLowEnergy.js verifies the complete signed table over every column of the joint period, involutions/disjointness, all smaller permitted positive *and* negative candidates, exact BigInt least-zero update, each row's cut count relative to its reference parity, full anchor return, exact initial deficit slots, and E constant along the whole replay. It ran odd k=1,3,5,7,9,15,25 (all synchronized, E=2,4,6,8,10,16,26), and even k=2,4 only as algebraic table diagnostics explicitly reporting synchronized=false. Source SHA256 d953eea1105196e4a9cb56d75f5a1648c2c8d800a38f6d13bbae0e07dc07d8d0, actual JS_EXIT=0. Main dot independently reconstructed and checked the full table for m=4,12,20,28, including full greedy and energies. These are abstract validation samples, not genuine new k. Reproduce node AlternatingSharpLowEnergy.js. No original H1 proof or official stock result.
