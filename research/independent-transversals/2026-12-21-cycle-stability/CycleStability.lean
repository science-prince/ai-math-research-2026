import Mathlib.Data.Finset.Card
import Std

open Finset
namespace CycleStability

def keep (r : Nat) (zero : Bool) (s : Nat) : Prop :=
  if zero then r < s else s ≤ r

instance (r : Nat) (z : Bool) (s : Nat) : Decidable (keep r z s) := by
  unfold keep
  infer_instance

theorem omit_one (m t : Nat) (ht : t ≤ m) (P : Nat → Prop) [DecidablePred P]
    (hn : ¬ P t) :
    ((Finset.range (m+1)).filter P).card ≤ m := by
  have ht' : t ∈ Finset.range (m+1) := by simp; omega
  have he : ((Finset.range (m+1)).erase t).card = m := by
    rw [Finset.card_erase_of_mem ht']
    simp
  apply Nat.le_trans ?_ (Nat.le_of_eq he)
  apply Finset.card_le_card
  intro s hs
  rw [Finset.mem_filter] at hs
  rw [Finset.mem_erase]
  refine ⟨?_, hs.1⟩
  rintro rfl
  exact hn hs.2

theorem omit_two (m i j : Nat) (hi : i ≤ m) (hj : j ≤ m) (hij : i ≠ j)
    (P : Nat → Prop) [DecidablePred P] (hni : ¬ P i) (hnj : ¬ P j) :
    ((Finset.range (m+1)).filter P).card ≤ m-1 := by
  have hi' : i ∈ Finset.range (m+1) := by simp; omega
  have hj' : j ∈ (Finset.range (m+1)).erase i := by
    rw [Finset.mem_erase]
    refine ⟨Ne.symm hij, ?_⟩
    simp
    omega
  have he : (((Finset.range (m+1)).erase i).erase j).card = m-1 := by
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi']
    simp
  rw [← he]
  apply Finset.card_le_card
  intro s hs
  rw [Finset.mem_filter] at hs
  rw [Finset.mem_erase, Finset.mem_erase]
  refine ⟨?_, ?_, hs.1⟩
  · rintro rfl
    exact hnj hs.2
  · rintro rfl
    exact hni hs.2

theorem single_pin (m r : Nat) (hr : r < m) (z : Bool) :
    ((Finset.range (m+1)).filter (keep r z)).card ≤ m := by
  cases z
  · apply omit_one m m (Nat.le_refl _) (keep r false)
    simp [keep]
    omega
  · apply omit_one m 0 (Nat.zero_le _) (keep r true)
    simp [keep]

theorem double_pin (m r t : Nat) (hrt : r < t) (ht : t < m) (z w : Bool) :
    ((Finset.range (m+1)).filter (fun s => keep r z s ∧ keep t w s)).card ≤ m-1 := by
  cases z <;> cases w
  · apply omit_two m m (m-1) (by omega) (by omega) (by omega)
    · simp [keep]
      omega
    · simp [keep]
      omega
  · apply omit_two m 0 m (by omega) (by omega) (by omega)
    · simp [keep]
    · simp [keep]
      omega
  · apply omit_two m 0 m (by omega) (by omega) (by omega)
    · simp [keep]
    · simp [keep]
      omega
  · apply omit_two m 0 1 (by omega) (by omega) (by omega)
    · simp [keep]
    · simp [keep]
      omega

theorem pin_substitute (n : Nat) (hn : 4 ≤ n) :
    (n-2)-1 = n-3 ∧ ((n-2)+1) = n-1 := by omega

theorem pair_rewrite (n d r a b : Int) :
    (n-2)*d*b+(n-3)*(r*a-b) =
      ((n-2)*d-(n-3))*b+(n-3)*r*a := by grind

theorem margin (n d r a b t : Rat)
    (hn : 4 ≤ n) (hd : 0 ≤ d) (hr : 0 ≤ r) (ha : a ≤ r)
    (ht : b ≤ 2*t*d*r)
    (hg : 2*(n-2)*t*d*d+(n-3)*a ≤ (n-2)*d*d) :
    0 ≤ (n-1)*r*d*d-a*d*d-(n-2)*b*d-(n-3)*r*a := by
  have h1 := Rat.mul_le_mul_of_nonneg_right ha (show 0 ≤ d*d by exact Rat.mul_nonneg hd hd)
  have h2 := Rat.mul_le_mul_of_nonneg_right ht (show 0 ≤ (n-2)*d by
    apply Rat.mul_nonneg <;> grind)
  have h3 := Rat.mul_le_mul_of_nonneg_right hg hr
  grind

theorem witness_arithmetic :
    2*4^6+(5*6-6)*4^4-4*12*4^3-3*(6*6-12)*4^2 = (10112:Int) ∧
    2*5^6+(5*18-18)*5^4-4*36*5^3-3*(18*18-36)*5^2 = (36650:Int) := by decide

#print axioms omit_one
#print axioms omit_two
#print axioms single_pin
#print axioms double_pin
#print axioms pin_substitute
#print axioms pair_rewrite
#print axioms margin
#print axioms witness_arithmetic
end CycleStability
