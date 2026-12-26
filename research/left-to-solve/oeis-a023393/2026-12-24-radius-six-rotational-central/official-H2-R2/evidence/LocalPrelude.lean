import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace OMA.S_oeis_a023393
def Packable (r : ℝ) (k : ℕ) : Prop :=
  ∃ c : Fin k → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖c i‖ + 1 ≤ r) ∧ ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)
end OMA.S_oeis_a023393

namespace OMA.R_oeis_a023393_R1
open OMA.S_oeis_a023393
def H2 : Prop :=
  ∀ r k : ℕ, (r, k) ∈ ([(6, 27), (7, 38), (8, 50), (9, 64), (10, 80), (11, 98), (12, 118)] :
    List (ℕ × ℕ)) → ¬ Packable r (k + 1)
end OMA.R_oeis_a023393_R1
