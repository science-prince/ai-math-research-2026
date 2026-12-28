# The first two colors beyond a proved band: period bound (independent analytic subresult)

Normalize the first allowed forward gap to (m>0), so a completed lower band blocks offsets (0, …, m−1) at all late columns. In the two-row projected greedy matching system, after the first row becomes confined, its only opening gap is (m). The second eventually has gaps (m) or (m+1). Their eventual additive periods divide (2m(m+1)).

## Why the hypotheses are valid on a two-row tail

Each row has finitely many pending right endpoints. If earlier rows never block a position beyond offset (m), the present row cannot keep a pending endpoint beyond offset (m) on a returning cycle: if the current maximum (E>m), the smallest free offset is at most (E+1), so after shifting its maximum is at most (E); any closing decreases the maximum. Nor can a state with maximum at most (m) grow above it. A live endpoint at (E) must eventually be harvested, hence the maximum eventually drops. Apply the same argument with threshold (m-1) to the first row (no earlier blocked offset beyond (m-1)) and threshold (m) to the second (extra earlier opening at most (m)). The valid tail cut for the exact earlier band is the one in `ProjectionTrace.lean`; it is not predicted just from a plot. These caps imply a finite state space and thus eventual periodicity. Extend a returning phase of the projected process periodically to integer time. No hypothesized period value is imposed.

## Flags and equations

Let (b_t) mean that the first row opens at time (t), (r_t) that the second row closes, (u_t) that the second row opens at gap (m+1), and (v_t) that it opens at gap (m). The first row's distance-(m) matching yields (b_{t-m}=1-b_t).

The only way that the second row has its own offset (m) pending at the current cut is if it opened at the long gap at time (t-1). That offset can also be blocked by the first row opening now. Thus
```
u_t=(1-r_t)(b_t ∨ u_{t-1}),
v_t=(1-r_t)(1-(b_t ∨ u_{t-1})),
r_t=v_{t-m} ∨ u_{t-m-1}.
```
The or is valid because distinct openings cannot reserve the same endpoint. Since (b_{t-m}=1-b_t), the closure equation simplifies to
```
r_t=u_{t-m-1} ∨ (b_t(1-r_{t-m})).
```
For (b_t=0), substitution gives (u_t=(1-u_{t-m-1})u_{t-1}). For (b_t=1), at time (t-m) the phase is (0), so (r_{t-m}=u_{t-2m-1}). Substitution now gives (u_t=(1-u_{t-m-1})u_{t-2m-1}).

## Quotienting the phase walk

Define (F(t)=t-1-2m b_t). Both equations imply (u_t ≤ u_{F(t)}). Fix any common finite period of the flags and take a multiple which is also a multiple of (2m). On that quotient, (F) is a permutation: each residue mod (2m) translates onto the previous residue class. A nondecreasing Boolean round-trip must be constant, so (u_t=u_{F(t)}). Equivalently, the Lean proof loops along the predecessor enough times to use the assumed (unspecified) positive period of (u) itself.

Along the next (2m) predecessor steps the residues visit all classes; exactly (m) have (b=1). Hence (F^{2m}(t)=t-2m(m+1)). This is a period of (u). Then (r_t=u_{t-m-1} ∨ (b_t(1-u_{t-2m-1}))) and (v_t=1-r_t-u_t) inherit it. The displacement at a closing is the negative distance of its unique earlier opening, either (-m) or (-(m+1)), so actual signed displacements inherit it. The least periods divide the shown shift by Euclidean subtraction of positive periods. If (m=4k), the positive bound is (8k(4k+1)) for the second color after a radius-((4k-1)) band, not a proof that the whole next eight-color block closes.

## Validation and scope

`D2Period.lean` proves exactly the integer-time flag identities, periodic predecessor argument and `flags_period` for arbitrary (m>0) and any already-returning phase of the long flag. The identification of those equations with the finite-state tail (small energy argument above), and recovery of signed mate positions, are paper proofs and are not marked as Lean-verified. Lean 4.33.1 `--trust=0 -DwarningAsError=true -j1 -M2250 --stdin`, EXIT0 2.711s, 5 audits `[propext, Quot.sound]`. SHA256 `b9267a2817e91458d04a4db2c334d43d7040d323c382a878b082788d77f6b7b8`. No stock check and no new official PR.

The third-row conjecture and all eight-row Band Induction remain open in this packet. This is an exact two-row result and a technique for subsequent phase constraints, not a proof of the full pattern. I do not assert precedence over earlier work.
