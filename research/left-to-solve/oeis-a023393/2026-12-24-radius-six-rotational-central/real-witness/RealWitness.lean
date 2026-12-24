import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 10000000
namespace A023393Witness

def points : Array (Int × Int) :=
  #[(4103877519, -2876366170),
   (4932957107, -903079382),
   (4893590910, 1096533716),
   (4075907745, 2921745068),
   (2609958671, 4282258040),
   (728900292, 4961685455),
   (-1268088388, 4851965584),
   (2056507091, -3013923640),
   (2959776796, -1229517275),
   (2920410599, 770095823),
   (1824349848, 2443013354),
   (-56708531, 3122440769),
   (918257679, 660038532),
   (-962800700, 1339465946)]

def point (i : Fin 28) : Int × Int :=
  let p := points[i.val % 14]!
  if i.val < 14 then p else (-p.1,-p.2)

def norm2 (p : Int × Int) : Int := p.1*p.1+p.2*p.2

def dist2 (p q : Int × Int) : Int := norm2 (p.1-q.1,p.2-q.2)

theorem center_bounds : ∀ i : Fin 28,
    norm2 (point i) * 10000000000 ≤ 251496232036 * 1000000000000000000 := by decide

theorem separation : ∀ i j : Fin 28, i < j →
    4000000000000000000 ≤ dist2 (point i) (point j) := by decide

theorem opposite_list : ∀ i : Fin 14,
    point ⟨i.val + 14, by omega⟩ =
       (-(point ⟨i.val, by omega⟩).1, -(point ⟨i.val, by omega⟩).2) := by decide

#print axioms A023393Witness.center_bounds
#print axioms A023393Witness.separation
#print axioms A023393Witness.opposite_list
end A023393Witness


namespace A023393Witness
noncomputable section
abbrev P2 := EuclideanSpace ℝ (Fin 2)

def realCenter (i : Fin 28) : P2 :=
  WithLp.toLp 2 ![((point i).1 : ℝ) / 1000000000, ((point i).2 : ℝ) / 1000000000]

private theorem realNormSq (i : Fin 28) :
    ‖realCenter i‖^2 = (norm2 (point i) : ℝ) / 1000000000000000000 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (((point i).1 : ℝ)/1000000000)^2 + (((point i).2 : ℝ)/1000000000)^2 = _
  unfold norm2
  push_cast
  ring

private theorem inside_real (i : Fin 28) : ‖realCenter i‖ + 1 ≤ (601494/100000 : ℝ) := by
  have h := center_bounds i
  have hh : (norm2 (point i) : ℝ) * 10000000000 ≤ (501494 : ℝ)^2 * 1000000000000000000 := by
    norm_num at *
    exact_mod_cast h
  have hs := realNormSq i
  have hp := norm_nonneg (realCenter i)
  nlinarith

private theorem realDistSq (i j : Fin 28) :
    dist (realCenter i) (realCenter j)^2 = (dist2 (point i) (point j) : ℝ) / 1000000000000000000 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (((point i).1 : ℝ)/1000000000-((point j).1 : ℝ)/1000000000)^2 +
    (((point i).2 : ℝ)/1000000000-((point j).2 : ℝ)/1000000000)^2 = _
  unfold dist2 norm2
  push_cast
  ring

private theorem real_separate_lt (i j : Fin 28) (hij : i < j) : 2≤dist (realCenter i) (realCenter j) := by
  have hh : (4000000000000000000 : ℝ) ≤ (dist2 (point i) (point j) : ℝ) := by exact_mod_cast separation i j hij
  have hq := realDistSq i j
  have h0 := dist_nonneg (x := realCenter i) (y := realCenter j)
  nlinarith

theorem real_separate (i j : Fin 28) (hij : i ≠ j) : 2≤dist (realCenter i) (realCenter j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact real_separate_lt _ _ h
  · rw [dist_comm]
    exact real_separate_lt _ _ h

theorem exact_real_packing :
    ∃ c : Fin 28 → P2,
      (∀ i, ‖c i‖ + 1 ≤ (601494/100000 : ℝ)) ∧
      ∀ i j, i≠j → 2≤dist (c i) (c j) :=
  ⟨realCenter,inside_real,real_separate⟩

#print axioms A023393Witness.exact_real_packing
end
end A023393Witness
