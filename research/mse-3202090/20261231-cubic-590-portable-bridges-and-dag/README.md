# 590³: three portable proof bridges and dormant Mathlib design

All three listed INIT checks are actual stock Lean 4.33.1 EXIT0 and
standard-only. Their combined significance is a repair of the real
dependency boundary, not a full analytic or finite Lean result.

1. **Weighted-gap combinatorics:** generic two-layer square completion
   for rational (\mu=u/D) with (D\le3u), in factor-cleared form,
   then exact distinct-pair threshold for (\mu=11/20):
   weight (1600d+880nc), gap (719n^2-800n).
   Its shift by the factorial prefactor for (n=5K) has the exact
   normalized coefficient; five new audits.
2. **Clipped tangent:** abstract ordered-field parabola on (0\le v\le1),
   including both clipped branches, and its combination with an
   explicit generic log-tangent axiom interface. Reuses the old
   portable log and vertex helper bodies. Two new named results,
   four in the complete raw audit. It makes no assertion about the
   yet-unrun Mathlib adapter.
3. **Same minor window:** exact two-coordinate .407 and same-selected-
   minor exponent-spread result. Only reorderings of the same column
   array occur, with permuted sums equal. The statement gives
   (500(D_1-D_2)<407(5KS)) for two signed permutation exponent
   orderings; five new audits, including the actual
   `norm_span_same_selected_minor`. The first attempt failed because
   core Init lacks the chosen contradiction tactic and is retained.

The existing full analytic Lean bound is still 645³. Full 590³
currently remains a paper proof plus these components and exact
[conservative endpoint checks](../20261231-cubic-590-conservative-endpoint-init/README.md).
The old finite Lean coverage remains 576. No CI trigger, pricing
action, runner changes, official submission, or finite sweep occurred.

## Proposed causal split, not an approved run

**A, smallest real bridge.** Five unchanged exact modules from the
successful #757 worker (17.3122 s actual independent compilation), then
`Cubic590Numeric` (eight audits from the same INIT certificate,
import split still unrun) and `Cubic590RealScalars` (eleven named targets,
unrun in this archive). This only instantiates the accepted 645
`exp_upper_num`, `exp_lower_num`, and `log_lt_from_lower`
interfaces at the new thresholds and all 63 node inputs. The first
proposed job does **not** need `CubicVerifiedRoots`, the 62.361 s
shared aggregate in the previous successful worker. Four exact cache
imports are listed in the JSON. Estimate 70–145 sec cold including
downloads/setup, cap **180 s/60 free credits** if separately authorized.
Check the live Free balance and exact known branch only when preparing
a real frozen runner; no new balance is asserted here.

**B, path to a true joint bound.** Retain the exact old
`CubicVerifiedRoots` aggregate byte-for-byte and its generic Cauchy
composition/limit and signed permutation/ideal/rank machinery.
Do not call its fixed 160000/82400 majorant as if it were new:
new `Cubic590WeightedCauchy` needs to connect checked low-pair
threshold to the existing normalized-row duplicate-vanishing argument,
then port term scaling, rectangular bound and limit
with the weight 1600/880 and the newly checked gap. A portable
alternative is a generic majorant explicit in both integer radii and
a low-coefficient hypothesis. In the real adapter set
`rad = exp (log (279/20)/1600)` so `rad^1600=13.95` and
`rad^(880*N)` is the second radius. No transcendental comparison
outside the checked scalar budget is needed for this equality.

In parallel, reuse `Cubic645Barycentric` with subdivision 20 and the
new clipped tangent, plus `Cubic645MomentBase` (selection transported
by permutation, exact rectangle square) and the new pure absolute grid
for the first and second actual-column weights. New adapters are
`Cubic590RowColumn` (real interpolation, both moments) and
`Cubic590JointUpper` (products and weighted majorant).
The five-phase .407 norm-window is already portable; the
`Cubic590CenteredNorm` adapter should only feed its window to the
generic canonical integer-norm and same-center cancellation,
not reprove the unit or reselect columns.

**C, root scales and terminal proof.** Use the *generic*
`CubicThresholdConjugates.construct_threshold_packet` at 590 (do not
import its specialized 645 conclusion), exact basic real/compex
log-series and root-order lemmas, and generic
`Cubic645GammaNorm` for the (q<2\gamma) norm step.
`Cubic590RootsGamma`, `Cubic590GeometryError`, and
`Cubic590Terminal` instantiate the new explicit log/shape data.
`Cubic590FullAnalytic.q_upper_even_590` should be the final named
target with exactly the same hypotheses as the accepted 645 theorem
and output (q<205379000). The rank chooser, integral order, and
real-complex maps are generic; no modifications to their accepted
proof files are needed. Final named audits and independent real
`.olean`s must be produced within the same ephemeral worker.
Do not claim they are already present from the previous job.
Measured shared old estimate: candidate 20 unchanged modules
126.7373 s of previous worker Lean time. Provisional eventual
full-job estimate **300–390 s**, proposed overall cap **480 s/160
credits** only after reachable new sources and precise dependency/byte
closure are frozen. No runner for B or C is ready or authorized.
