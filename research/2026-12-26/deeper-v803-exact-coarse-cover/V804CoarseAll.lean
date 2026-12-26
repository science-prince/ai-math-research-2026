import V804CoarseA
import V804CoarseB
import V804CoarseC
import V804CoarseD
import V804CoarseE
import V804CoarseF
namespace A023393CoarseInventory
open A023393CoarseCycles
theorem initial_216_cover {m θ : Nat→ℝ} (h : Handler m θ) (b : Fin 6) (q : Fin 36)
    (p : Pose (rawAt b) (phaseAt q) m θ) : False := by
  fin_cases b
  · exact cover0 h q p
  · exact cover1 h q p
  · exact cover2 h q p
  · exact cover3 h q p
  · exact cover4 h q p
  · exact cover5 h q p
end A023393CoarseInventory
#print axioms A023393CoarseInventory.initial_216_cover
