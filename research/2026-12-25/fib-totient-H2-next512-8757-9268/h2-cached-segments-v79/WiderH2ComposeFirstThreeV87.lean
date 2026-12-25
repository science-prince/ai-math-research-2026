import WiderH2Segment7733
import WiderH2Segment8245
import WiderH2Segment8757

namespace WiderH2ComposedV87

/-- Local composition of three existing adjacent Lean proof modules. -/
theorem covered : WiderH2WindowProd.Claim 7733 9268 :=
  WiderH2WindowProd.glue
    (WiderH2WindowProd.glue WiderH2Segment7733.covered WiderH2Segment8245.covered)
    WiderH2Segment8757.covered

#print axioms covered
end WiderH2ComposedV87
