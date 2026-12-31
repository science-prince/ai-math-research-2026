# Actual selected-column linear and square moments for 590³

Actual stock Init replay, Lean 4.33.1, EXIT0 with five named
standard-only audits, about 8s. Retains two failed proof diagnostics
and the earlier successful V3, which omitted the final checked scale
identity. Do not sum the same moment proofs across versions.

Write (W=(R-1)m+(S-1)) and
(z_{rw}=m(2r+1-R)+(2w+1-S)). For the **same** arbitrary injective
selected column array the exact verified inequalities are
[
  68\sum |z_{rw}|\le RS(35W+33(S-1)),\qquad
 102\sum z_{rw}^{2}\le36RSW^2.
]
The square bound assumes (R\ge35) and (1\le S\le m);
the absolute bound assumes (R\ge35) and (1\le S). They
use exact integer bounds for the complete rectangle and an actual
injection/finite-list containment proof, not assumed abstract scalar
moments. Replayed unused simp warnings are preserved.

The now-audited identity is (z_{rw}=2(rm+w)-W).
With the paper's (z_{\mathrm{paper}}=(rm+w-W/2)/m) this is
(2m z_{\mathrm{paper}}); hence its normalized
(v=2m|z_{\mathrm{paper}}|/W=|z_{rw}|/W), with (W>0) by
the actual positive width lemma. Dividing the first bound by (68W)
gives the slightly stronger coefficient (33/68) of ((S-1)/W),
compared with the conservative (1/2=34/68) in the already
proved numerical endpoint. The square coefficient is the same
(36/102). The integer bridge alone does not establish the final
Mathlib pressure/product or analytic theorem.

The qualified state of the work remains verified Lean (645^3)
analytic and 576 fully excluded finite lanes; 590³ is the newer
paper cutoff. This stage changes neither confirmed extent, and was
done locally with no CI trigger.
