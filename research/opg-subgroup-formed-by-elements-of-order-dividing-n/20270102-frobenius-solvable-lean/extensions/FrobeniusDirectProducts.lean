import FrobeniusElementary

namespace FrobeniusDirectProducts

open FrobeniusElementary

private theorem gcdFactors_dvd {n a b : ℕ} (hn : 0 < n) (h : n ∣ a*b) :
    n ∣ (n.gcd a) * (n.gcd b) := by
  let d := n.gcd a
  have hd : 0 < d := Nat.gcd_pos_of_pos_left a hn
  have hn' : d * (n/d)=n := by simpa [mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_left n a)
  have ha' : d * (a/d)=a := by simpa [mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_right n a)
  have e : d * (n/d).gcd (a/d) = d*1 := by
    rw [← Nat.gcd_mul_left, hn', ha', mul_one]
  have cop : Nat.Coprime (n/d) (a/d) := Nat.eq_of_mul_eq_mul_left hd e
  have hdvd : d*(n/d) ∣ d*((a/d)*b) := by
    rw [hn', ← mul_assoc, ha']
    exact h
  have qB : n/d ∣ b := cop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hd hdvd)
  have qN : n/d ∣ n := ⟨d,by simpa [mul_comm] using hn'.symm⟩
  simpa only [hn'] using Nat.mul_dvd_mul_left d (Nat.dvd_gcd qN qB)

private theorem powGcd {G : Type} [Group G] (n : ℕ) (g : G) :
    g^n = 1 ↔ g^(n.gcd (Nat.card G)) = 1 := by
  simp only [← orderOf_dvd_iff_pow_eq_one]
  exact ⟨fun h => Nat.dvd_gcd h (orderOf_dvd_natCard g),
    fun h => h.trans (Nat.gcd_dvd_left _ _)⟩

theorem product_of_lower {G W : Type} [Group G] [Group W] [Finite G] [Finite W]
    (lo : Lower G) (lw : Lower W) (hG : Equality G) (hW : Equality W) :
    Equality (G × W) := by
  intro n hn hd hr
  let a := n.gcd (Nat.card G)
  let b := n.gcd (Nat.card W)
  have a0 : 0 < a := Nat.gcd_pos_of_pos_left _ hn
  have b0 : 0 < b := Nat.gcd_pos_of_pos_left _ hn
  have ad : a ∣ Nat.card G := Nat.gcd_dvd_right _ _
  have bd : b ∣ Nat.card W := Nat.gcd_dvd_right _ _
  have split : roots (G × W) n ≃ roots G a × roots W b :=
    { toFun := fun z => (⟨(z:G×W).1,(powGcd n _).mp (congrArg Prod.fst z.2)⟩,
                         ⟨(z:G×W).2,(powGcd n _).mp (congrArg Prod.snd z.2)⟩)
      invFun := fun z => ⟨((z.1:G),(z.2:W)), Prod.ext
                         ((powGcd n _).mpr z.1.2) ((powGcd n _).mpr z.2.2)⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun z => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  have rootsProduct : (roots G a).ncard * (roots W b).ncard = n := by
    change Nat.card (roots G a) * Nat.card (roots W b) = n
    rw [← Nat.card_prod, ← Nat.card_congr split]
    exact hr
  rw [Nat.card_prod] at hd
  have nd : n ∣ a*b := gcdFactors_dvd hn hd
  have A := lo a a0 ad
  have B := lw b b0 bd
  have ab : a*b=n := le_antisymm
    (by rw [← rootsProduct]; exact Nat.mul_le_mul A B)
    (Nat.le_of_dvd (Nat.mul_pos a0 b0) nd)
  have ca : (roots G a).ncard = a := by
    apply le_antisymm _ A
    by_contra! h
    have h1 := Nat.mul_lt_mul_of_pos_right h b0
    have h2 := Nat.mul_le_mul_left (roots G a).ncard B
    exact (lt_irrefl (a*b)) (by simpa only [rootsProduct, ← ab] using lt_of_lt_of_le h1 h2)
  have cb : (roots W b).ncard = b := by
    apply le_antisymm _ B
    by_contra! h
    have h1 := Nat.mul_lt_mul_of_pos_left h a0
    have h2 := Nat.mul_le_mul_right (roots W b).ncard A
    exact (lt_irrefl (a*b)) (by simpa only [rootsProduct, ← ab] using lt_of_lt_of_le h1 h2)
  obtain ⟨K,hK⟩ := hG a a0 ad ca
  obtain ⟨L,hL⟩ := hW b b0 bd cb
  refine ⟨K.prod L,?_⟩
  rw [Nat.card_congr (Subgroup.prodEquiv K L).toEquiv,Nat.card_prod,hK,hL,ab]


#print axioms product_of_lower

end FrobeniusDirectProducts
