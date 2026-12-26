import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

syntax "over" term : term

namespace A023393HighestSimpleGates
theorem no_four_of_three_asym
    (slot : Fin 4→Fin 3) (x u v : Fin 4→ℝ) (W : Fin 4→Fin 4→ℝ)
    (lo hi cap : Fin 3→ℝ)
    (hc : ∀ k,hi k-lo k ≤ cap k)
    (hx : ∀ i,lo (slot i)+u i ≤ x i ∧ x i ≤ hi (slot i)-v i)
    (hW : ∀ i j,i ≠ j → x i ≤ x j → W i j ≤ x j-x i)
    (hover : ∀ i j,i ≠ j → slot i=slot j → cap (slot i)< u i+W i j+v j) : False := by
  have collide : ∀ i j,i ≠ j → slot i=slot j → x i ≤ x j → False := by
    intro i j he hs hxy
    have hlo := (hx i).1
    have hhi := (hx j).2
    rw [←hs] at hhi
    linarith only [hlo,hhi,hc (slot i),hW i j he hxy,hover i j he hs]
  have inj : Function.Injective slot := by
    intro i j hs
    by_contra H
    rcases le_total (x i) (x j) with Q | Q
    · exact collide i j H hs Q
    · exact collide j i (Ne.symm H) hs.symm Q
  have h := Fintype.card_le_of_injective slot inj
  norm_num at h

end A023393HighestSimpleGates

namespace A023393ThreeLowFourHighCapacity
open A023393HighestSimpleGates
noncomputable section

def leftLow (k : Fin 3) : Fin 3 := k
def rightLow (k : Fin 3) : Fin 3 := if k=0 then 1 else if k=1 then 2 else 0
def thirdLow (k : Fin 3) : Fin 3 := if k=0 then 2 else if k=1 then 0 else 1

def lowEnd (θ : Fin 3→ℝ) (k : Fin 3) : ℝ := θ (leftLow k)
def highEnd (θ : Fin 3→ℝ) (k : Fin 3) : ℝ := if k=2 then Real.pi else θ (rightLow k)

def placement (θ : Fin 3→ℝ) (x : ℝ) : Fin 3 :=
  if x ≤ θ 1 then 0 else if x ≤ θ 2 then 1 else 2

def gapCap (w : Fin 3→Fin 3→ℝ) (k : Fin 3) : ℝ :=
  Real.pi-w (leftLow k) (thirdLow k)-w (thirdLow k) (rightLow k)

theorem span_le_complement {θ : Fin 3→ℝ} {w : Fin 3→Fin 3→ℝ}
    (anchor : θ 0=0) (order : Monotone θ) (sym : ∀ a b,w a b=w b a)
    (W : ∀ a b,a ≠ b → w a b≤ |θ b-θ a| ∧ w a b≤ Real.pi-|θ b-θ a|)
    (k : Fin 3) : highEnd θ k-lowEnd θ k≤ gapCap w k := by
  have q₀ := W 0 2 (by decide)
  have q₁ := W 1 2 (by decide)
  have q₂ := W 0 1 (by decide)
  rw [abs_of_nonneg (sub_nonneg.mpr (order (by decide : (0:Fin 3) ≤ 2)))] at q₀
  rw [abs_of_nonneg (sub_nonneg.mpr (order (by decide : (1:Fin 3) ≤ 2)))] at q₁
  rw [abs_of_nonneg (sub_nonneg.mpr (order (by decide : (0:Fin 3) ≤ 1)))] at q₂
  fin_cases k
  · change θ 1-θ 0 ≤ Real.pi-w 0 2-w 2 1
    rw [sym 2 1]
    linarith only [q₀.2,q₁.1]
  · change θ 2-θ 1 ≤ Real.pi-w 1 0-w 0 2
    rw [sym 1 0]
    linarith only [q₂.1,q₀.2]
  · change Real.pi-θ 2 ≤ Real.pi-w 2 1-w 1 0
    rw [sym 2 1,sym 1 0]
    linarith only [anchor,q₁.1,q₂.1]

theorem placed_spokes {θ : Fin 3→ℝ} {x : ℝ} {v : Fin 3→ℝ}
    (anchor : θ 0=0) (_order : Monotone θ) (hx : 0 ≤ x)
    (A : ∀ k,v k≤ |x-θ k| ∧ v k≤ Real.pi-|x-θ k|) :
    lowEnd θ (placement θ x)+v (leftLow (placement θ x))≤ x ∧
    x ≤ highEnd θ (placement θ x)-v (rightLow (placement θ x)) := by
  have Z0 : θ 0 ≤ x := by rw [anchor]; exact hx
  by_cases h1 : x ≤ θ 1
  · have B := (A 0).1
    have C := (A 1).1
    rw [abs_of_nonneg (sub_nonneg.mpr Z0)] at B
    rw [abs_of_nonpos (sub_nonpos.mpr h1)] at C
    simp only [placement,if_pos h1]
    constructor
    · change θ 0+v 0 ≤ x
      linarith only [B]
    · change x ≤ θ 1-v 1
      linarith only [C]
  · by_cases h2 : x ≤ θ 2
    · have B := (A 1).1
      have C := (A 2).1
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h1))] at B
      rw [abs_of_nonpos (sub_nonpos.mpr h2)] at C
      simp only [placement,if_neg h1,if_pos h2]
      constructor
      · change θ 1+v 1 ≤ x
        linarith only [B]
      · change x ≤ θ 2-v 2
        linarith only [C]
    · have B := (A 2).1
      have C := (A 0).2
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h2))] at B
      rw [abs_of_nonneg (sub_nonneg.mpr Z0)] at C
      simp only [placement,if_neg h1,if_neg h2]
      constructor
      · change θ 2+v 2 ≤ x
        linarith only [B]
      · change x ≤ Real.pi-v 0
        linarith only [C,anchor]

/-- Four high rays cannot fit into three genuine low-ray gaps if the
three separately proved two-high costs all exceed available lengths. -/
theorem capacity_contradiction (θ : Fin 3→ℝ) (x : Fin 4→ℝ)
    (w : Fin 3→Fin 3→ℝ) (v : Fin 3→Fin 4→ℝ) (W : Fin 4→Fin 4→ℝ)
    (anchor : θ 0=0) (order : Monotone θ) (sym : ∀ a b,w a b=w b a)
    (hX : ∀ i,0 ≤ x i)
    (low : ∀ a b,a ≠ b → w a b≤ |θ b-θ a| ∧ w a b≤ Real.pi-|θ b-θ a|)
    (lowHigh : ∀ a i,v a i≤ |x i-θ a| ∧ v a i≤ Real.pi-|x i-θ a|)
    (high : ∀ i j,i ≠ j → x i ≤ x j → W i j ≤ x j-x i)
    (hOver : ∀ k i j,i ≠ j →
      gapCap w k < v (leftLow k) i+W i j+v (rightLow k) j) : False := by
  let slot (i : Fin 4) := placement θ (x i)
  let u (i : Fin 4) := v (leftLow (slot i)) i
  let z (i : Fin 4) := v (rightLow (slot i)) i
  have SX (i : Fin 4) : lowEnd θ (slot i)+u i≤ x i ∧ x i≤ highEnd θ (slot i)-z i :=
    placed_spokes anchor order (hX i) (fun k => lowHigh k i)
  have O : ∀ i j,i ≠ j → slot i=slot j → gapCap w (slot i) < u i+W i j+z j := by
    intro i j h E
    dsimp only [u,z]
    rw [←E]
    exact hOver (slot i) i j h
  exact no_four_of_three_asym slot x u z W (lowEnd θ) (highEnd θ) (gapCap w)
    (span_le_complement anchor order sym low) SX high O

end
end A023393ThreeLowFourHighCapacity

#print axioms A023393HighestSimpleGates.no_four_of_three_asym
#print axioms A023393ThreeLowFourHighCapacity.capacity_contradiction
