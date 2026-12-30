# Derived energy gives a sharp-form local bound on every new birth

dot/Wider, 2026-12-30. General short corollary of DerivedL1Lyapunov, not a universal bound on true-origin energy.

Use exactly the earlier static blocker pre-gap model of 2r rows (m≥1, r≥1), finite nonnegative pending sets, L=m+r−1, reference f and error e_g, L1 energy E at the current cut. Let R count current transition new births outside [m,L]; M count skipped slots in [m,L]. Put P_tail=Σ_{g>L}a_g, which is entirely positive error mass because f_g=0 there.

If a particular new birth chooses G>L, every integer slot h in [L+1,G] either is assigned as a new birth in this transition (including G itself; at most R such slots), or, if still unassigned, must be occupied in the choosing row's original pending set (otherwise it would have been an earlier available permitted choice). These latter distinct skipped indices above L each contribute at least one to P_tail. Therefore
    G−L ≤ R+P_tail .
This estimate does not need a width restriction, any row-order assumption beyond literal first-free, or parity synchronization.

To bound R independently of the tail mass, if M>0 take the largest missing slot g∈[m,L]. Every birth at a higher index (there are L−g+R of them since no larger in-band slot is missing) skipped g, so a_g≥L−g+R, and e_g≥R. This is a positive error *inside* the intended band, disjoint from the P_tail terms of E. If M=0, use M−R=e_0 from the earlier exact birth-count identity: e_0=−R, so |e_0|=R; since m≥1, index0 is disjoint from those tail error terms. In either case
    E ≥ R+P_tail.
Consequently every new birth gap is at most L+E (also trivially true when G≤L).

By the prior L1 monotonicity, an initial energy E0 at a mature inner-band cut guarantees G≤L+E0 for every later new birth in these 2r rows. Initial pending endpoints from before the cut are finite and close after finite time, so all sufficiently late actual row displacements have that absolute bound when the projected recurrence represents an involution. This can improve a naive sequential-row exterior width bound when the origin energy is small, and gives a finite-width restriction for low-energy plateau classification, without assuming any individual-row periodicity. It does not imply E0 small for arbitrary origin or E eventually zero. No new true-width count or stock claim.
