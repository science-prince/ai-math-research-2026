# Monotone derived-profile L1 energy for arbitrary post-band projected states

dot/Wider, 2026-12-30. General structural paper theorem for a 2r-row projected recurrence with a static inner-band blocker. No convergence to zero claimed, nor actual-origin bound. It applies to the genuine exterior projected dynamics once the lower band is mature.

Let m≥1 be the first allowed *pre-shift birth displacement*, r≥1, L=m+r−1, and take 2r rows, each with an arbitrary finite pending set of nonnegative relative future endpoint indices at a column cut. At a transition, a row containing index0 closes (remove that bit and add no birth). Otherwise it opens, adding the first unoccupied index g≥m, excluding indices already used by *new births* of earlier rows in this transition. New births have distinct positive indices, because m≥1 and the common blocker includes 0,…,m−1. A close does not block any positive new-birth index (its actual mate lies earlier); a row's own pending bits, including bits put there earlier, are unavailable. Shift every row's remaining pending indices down by one. This is exactly the pre-gap convention used in previous genuine mex projections, not a substitution of the textual paper's post-shift incubator index. Finite support ensures a first-free index always exists; no initial width restriction, row synchronization or periodicity assumption is used.

Let a_g be the number of rows with pending index g, g≥0. Let the stable reference profile be
    f_g=r if 0≤g<m,
        L−g if m≤g≤L,
        0 if g>L.
For r=4 this is the usual desired eight-row full exterior band profile: r copies for all short future indices, then r−1,r−2,…,1,0. This matches the correct pre-shift gap convention; for a recurrence written with post-shift exclusions use the corresponding translated m. Set e_g=a_g−f_g, E=Σ_{g≥0}|e_g|. The sum is finite. The ideal stable transition has one new birth at every g∈[m,L], no other birth, and exactly r opens; f is a fixed derived profile under its shift.

## Exact monotonic inequality

Let B=2r−a_0 be the actual number of opens, one distinct birth from each. Inside [m,L] let M be the count of slots with no new birth (“missing”), and let R be the number of births strictly beyond L. Then B=r−M+R, hence M−R=a_0−r=e_0. List the missing slot indices in decreasing order g_1>…>g_M. Every actual new birth larger than g_k skipped g_k even though it was never occupied by a new birth in this transition: because g_k is permitted by the static lower blocker and first-free was chosen, its originating row must already contain pending index g_k. There are exactly L−g_k−(k−1) actual births in the upper portion of [m,L], and R overflow births. The originating rows are distinct, and they are counted in the original a_{g_k}; no newly inserted cross-row duplicates or closing-row restrictions enter this count. Therefore
    a_{g_k} ≥ L−g_k−(k−1)+R,
    e_{g_k} ≥ R−k+1.
In particular if M_+ is the number of missing slots at which e_g>0, then M_+≥min(M,R).

The transition removes e_0 entirely. For g≥1 it shifts the error, adding one at overflow birth slots (where f_g=0 and e_g≥0), subtracting one at missing slots (relative to the ideal birth), and leaving it unchanged elsewhere, since f_{g−1}=f_g+[m≤g≤L]. An overflow adds one to the L1 energy. A missing slot subtracts one from the energy if e_g>0, and adds one if e_g≤0. The exact change is thus
    E'−E = −|e_0| + R+M−2M_+
          = 2(R−M_+−max(−e_0,0)).
If e_0≥0, then M≥R and M_+≥R, proving nonpositivity. If e_0<0, then M<R and M_+≥M, while M_+≤M by definition, so M_+=M and R−M=−e_0; equality holds. In all cases E'≤E.

This is stronger than just stable forward invariance; no proof all E eventually vanish follows. When E=0, the next energy is zero and all subsequent profiles stay exactly stable by induction. Moreover then e_0=0 and all missing e_g=0, forcing M_+=0 and R=0 by the inequality; M=R=0, and every exterior slot m,…,L receives exactly one new birth. Thus a single exact derived-profile match is a sufficient clean-band certificate for every subsequent column, without any assumption of returning individual row phases. Equivalently one can prove the stable case directly by considering the largest still-unused allowed slot at the first proposed overflow.

For equality at positive E, if e_0≥0 then exactly R missing slots have positive error, namely the R largest missing slots that are forced positive by the previous count; all smaller missing slots must have nonpositive error. If e_0<0 equality is automatic, with every missing slot positive. These characterize the exact single-step L1 plateau conditions, not a classification of all positive-energy cycles. Earlier explicit synthetic overflowing periodic models show that positive-energy plateaus really exist in synchronized exterior dynamics. No universal convergence follows from this Lyapunov function.

Relation to earlier work: Hennessey's Section 9 introduces the derived profile and calls its stable pattern, and explains how all periodic states being stable would imply a band (arXiv:2401.07943v1 §9.3, Proposition 9.3). This theorem proves the single-state forward-invariance and the exact quantitative L1 monotonicity for the general 2r-row pre-gap transition. Previous packets established row-specific Hamming coupling and final transport annihilation, not this aggregate derived-profile monotone inequality. No claim of broader literature novelty beyond those checked sources.

## Independent transition diagnostics

DerivedL1Audit.js (SHA256 4cf5251da648b7bea2b326617b13b15bb1a5aa57588760d6f4bc088725b0be15, JS_EXIT=0) evaluates set-based direct projected transitions, builds the actual pending profiles before/after, checks the exact M−R relation, each ordered missing-slot inequality, the exact L1 difference, and stable forward invariance. It exhausts all masks for (m,r,W)=(1,1,4),(2,1,5),(1,2,4),(2,2,4) (256+1024+65536+65536=132352 initial states), and independently checks 10000 deterministic random 8-row states for each m=4,8,20 with respective widths m+10. Total 162352 transition tests, all exact comparisons pass; the full log distinguishes equality/strict decrease and stable cases. These are abstract diagnostics without assuming parity, not new real-origin k results. Reproduce node DerivedL1Audit.js. No stock Lean proof.

Main dot independently reviewed the general monotonicity proof and implemented a separate bitmask recurrence for all 132,352 exhaustive small-mask transitions. Its equality/strict/stable counts (208/48/2, 832/192/4, 46672/18864/24, 46672/18864/144) exactly match this set-based audit. The 30,000 random masks were run by Wider only.
