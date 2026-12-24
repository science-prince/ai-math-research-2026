import Mathlib

namespace Golf35Rotate

def Row (f a b c : ℕ) : Prop :=
  a + 3*b + 5*c = f ∧ a + b + c ≤ 7 ∧ (a + b + c) % 2 = 1

theorem manyRoundsOne (f m k T B t M : ℕ)
    (hfm : f + 2*m = 35) (hf : f ≤ 7) (hk : k ≤ 2)
    (ht : t + M + f*(4*k) = f*m) (hM : M ≤ f)
    (hB : 6*B ≤ f*(f-1)) (hT : T ≤ m)
    (ht' : t = T + 2*B) : f = 1 := by
  have H : f = 1 ∨ f = 3 ∨ f = 5 ∨ f = 7 := by omega
  rcases H with h|h|h|h
  · exact h
  · subst f
    have hm : m = 16 := by omega
    subst m
    norm_num at *
    omega
  · subst f
    have hm : m = 15 := by omega
    subst m
    norm_num at *
    omega
  · subst f
    have hm : m = 14 := by omega
    subst m
    norm_num at *
    omega

theorem noSevenAllSwapped (f m : ℕ) (h : f + 2*m = 35) (hm : 16 ≤ m) :
    f = 1 ∨ f = 3 := by omega

theorem sevenTwoRows (a b c A B C M : ℕ)
    (h : Row 7 a b c) (h' : Row 7 A B C)
    (hC : c + C ≤ 1) (hT : 2*(a+A)+(b+B) ≤ 14)
    (hM : M ≤ 7) (hP : 3*(b+B)+10*(c+C)+(7-M) = 21) :
    b+B = 2 ∧ c+C = 1 := by
  rcases h with ⟨h1, h2, h3⟩
  rcases h' with ⟨h1', h2', h3'⟩
  have hs : (c=0 ∧ C=0) ∨ (c=1 ∧ C=0) ∨ (c=0 ∧ C=1) := by omega
  rcases hs with ⟨hc,hC'⟩ | ⟨hc,hC'⟩ | ⟨hc,hC'⟩ <;>
    simp [hc,hC'] at h1 h1' hP ⊢ <;> omega

theorem sevenTwoTriplesOtherRow (a b c A B C : ℕ)
    (h : Row 7 a b c) (h' : Row 7 A B C)
    (hB : b+B = 2) (hC : c+C = 1) :
    (c = 1 ∧ B = 2) ∨ (C = 1 ∧ b = 2) := by
  rcases h with ⟨h1, h2, h3⟩
  rcases h' with ⟨h1', h2', h3'⟩
  omega

theorem noTwoFives {α : Type*} [DecidableEq α] (U F G : Finset α)
    (hF : F ⊆ U) (hG : G ⊆ U) (hU : U.card = 7)
    (h₁ : F.card = 5) (h₂ : G.card = 5) : 3 ≤ (F ∩ G).card := by
  have h := Finset.card_union_add_card_inter F G
  have hh : (F ∪ G).card ≤ U.card := Finset.card_le_card (Finset.union_subset hF hG)
  omega

theorem noTwoTriplesOutsideFive {α : Type*} [DecidableEq α] (U F A B : Finset α)
    (hF : F ⊆ U) (hA : A ⊆ U) (hB : B ⊆ U)
    (h7 : U.card = 7) (h5 : F.card = 5) (hA3 : A.card = 3) (hB3 : B.card = 3)
    (hAF : (A ∩ F).card ≤ 1) (hBF : (B ∩ F).card ≤ 1)
    (hAB : Disjoint A B) : False := by
  have hc₁ := Finset.card_sdiff_add_card_inter A F
  have hc₂ := Finset.card_sdiff_add_card_inter B F
  have hc₃ := Finset.card_sdiff_add_card_eq_card hF
  have hsA : A \ F ⊆ U \ F := by
    intro u hu
    exact Finset.mem_sdiff.mpr ⟨hA (Finset.mem_sdiff.mp hu).1, (Finset.mem_sdiff.mp hu).2⟩
  have hsB : B \ F ⊆ U \ F := by
    intro u hu
    exact Finset.mem_sdiff.mpr ⟨hB (Finset.mem_sdiff.mp hu).1, (Finset.mem_sdiff.mp hu).2⟩
  have hd : Disjoint (A \ F) (B \ F) :=
    Disjoint.mono (by intro u hu; exact (Finset.mem_sdiff.mp hu).1)
      (by intro u hu; exact (Finset.mem_sdiff.mp hu).1) hAB
  have hc₄ := (Finset.card_union_eq_card_add_card).2 hd
  have hc₅ := Finset.card_le_card (Finset.union_subset hsA hsB)
  omega

theorem fiveTwoRows (a b A B M : ℕ)
    (h : Row 5 a b 0) (h' : Row 5 A B 0)
    (hM : M ≤ 5) (hP : 3*(b+B)+(5-M) = 10) :
    b = 1 ∧ B = 1 ∧ M = 1 := by
  rcases h with ⟨h1, h2, h3⟩
  rcases h' with ⟨h1', h2', h3'⟩
  omega

theorem threeMissedTriangleArithmetic (M : ℕ) (hM : M ≤ 3)
    (hP : 3-M = 3) : M = 0 := by omega

theorem twoPowerDvdTriples (a : ℕ) (h : 2^a ∣ 8*7*6) : 2^a ≤ 16 := by
  by_contra! h'
  have ha : 4 < a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by norm_num; exact h')
  have hd : 2^5 ∣ 2^a := Nat.pow_dvd_pow 2 (by omega)
  exact (by decide : ¬ (2^5 : ℕ) ∣ 8*7*6) (hd.trans h)

theorem twoPowerDvdSix (a n : ℕ) (h : 2^a ∣ n) (hn : n = 6) : 2^a ≤ 2 := by
  subst n
  by_contra! h'
  have ha : 1 < a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by norm_num; exact h')
  have hd : 2^2 ∣ 2^a := Nat.pow_dvd_pow 2 (by omega)
  exact (by decide : ¬ (2^2 : ℕ) ∣ 6) (hd.trans h)

theorem noOrderFourTwoFixed (a b c : ℕ)
    (h : a + 2*b + 4*c = 8) (hf : a+2*b = 2) : False := by omega

theorem orbitSixDvd (n orbs : ℕ) (hn : 0 < n)
    (h : 8 + 2*(n-1) = orbs*n) : n ∣ 6 := by
  have hn' : n-1+1=n := by omega
  have he : 8 + 2*(n-1) = 2*n+6 := by omega
  have hd : n ∣ 2*n+6 := ⟨orbs, by calc
    2*n+6 = orbs*n := he.symm.trans h
    _ = n*orbs := Nat.mul_comm _ _⟩
  have hm : n ∣ 2*n := ⟨2, Nat.mul_comm 2 n⟩
  exact (Nat.dvd_add_iff_right (n := 6) hm).mpr hd

theorem fourPointTemplate (f t : ℕ) (hf : 35=f+4*t) (hm : f=3) : t=8 := by omega

def adjacentMatch1 : Fin 4 → Fin 4 := ![1,0,3,2]
def adjacentMatch2 : Fin 4 → Fin 4 := ![3,2,1,0]
def vertexReflection : Fin 4 → Fin 4 := ![0,3,2,1]

theorem adjacentMatchesCompose : ∀ i : Fin 4,
    adjacentMatch1 (adjacentMatch2 i) = i+2 ∧
    adjacentMatch2 (adjacentMatch1 i) = i+2 := by decide

theorem shiftedVertexReflectionIsFixedFree : ∀ i : Fin 4, vertexReflection i + 1 ≠ i := by decide

#print axioms adjacentMatchesCompose
#print axioms shiftedVertexReflectionIsFixedFree
#print axioms manyRoundsOne
#print axioms noSevenAllSwapped
#print axioms sevenTwoRows
#print axioms sevenTwoTriplesOtherRow
#print axioms noTwoFives
#print axioms noTwoTriplesOutsideFive
#print axioms fiveTwoRows
#print axioms threeMissedTriangleArithmetic
#print axioms twoPowerDvdTriples
#print axioms twoPowerDvdSix
#print axioms noOrderFourTwoFixed
#print axioms orbitSixDvd
#print axioms fourPointTemplate

end Golf35Rotate
