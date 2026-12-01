/-!
# Square-product rigidity for four squarefree semiprimes

Step H2 of Steven Enamakel's reduction of the Cambie–Weisenberg semiprime construction.
The incidence and pairing lemmas below are adapted from the stronger prime-or-semiprime
result in `ErdosProblems/Erdos888/LowerRigidity.lean` in the plby/lean-proofs repository.
Source: https://github.com/plby/lean-proofs/blob/dfe2d78128b493c572cf525b1b8edf4897fb7664/src/latest/ErdosProblems/Erdos888/LowerRigidity.lean
The source credits Przemek Chojecki and GPT-5.5 Pro for the mathematical solution,
and OpenAI Codex and GPT-5.6 Sol for the Lean formalization.
Copyright (c) 2026 Boris Alexeev. Adapted under the Apache License, Version 2.0.

This specialization supplies two distinct prime factors for each of the four integers.
-/

namespace OMA.SemiprimeRigidity

/-- A squarefree integer with exactly one or two distinct prime factors.
These are precisely primes and squarefree semiprimes. -/
def IsPrimeOrSquarefreeSemiprime (m : ℕ) : Prop :=
  Squarefree m ∧ (m.primeFactors.card = 1 ∨ m.primeFactors.card = 2)

theorem of_distinct_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    IsPrimeOrSquarefreeSemiprime (p * q) := by
  have hcop := (Nat.coprime_primes hp hq).2 hlt.ne
  refine ⟨(Nat.squarefree_mul hcop).2 ⟨hp.squarefree, hq.squarefree⟩, Or.inr ?_⟩
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero]
  simp [hp, hq, hlt.ne]

private theorem support_nonempty_of_card_pos {f : α →₀ ℕ}
    (h : 0 < f.support.card) : ∃ x, 0 < f x := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h
  exact ⟨x, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)⟩

private theorem no_three_of_support_card_le_two {f : α →₀ ℕ}
    (hcard : f.support.card ≤ 2) {x y z : α}
    (hx : 0 < f x) (hy : 0 < f y) (hz : 0 < f z) :
    x = y ∨ x = z ∨ y = z := by
  classical
  by_contra h
  push Not at h
  have hmemx : x ∈ f.support := Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hx)
  have hmemy : y ∈ f.support := Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hy)
  have hmemz : z ∈ f.support := Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hz)
  have hsub : ({x, y, z} : Finset α) ⊆ f.support := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hmemx
    · exact hmemy
    · exact hmemz
  have hthree : ({x, y, z} : Finset α).card = 3 := by
    simp [h.1, h.2.1, h.2.2]
  have := Finset.card_le_card hsub
  omega

/-- The combinatorial core of the construction.  A binary vector of support
size one or two is an edge (a singleton is allowed).  If four such edges
have even total degree at every vertex, then one of the three pairings has
the same integer incidence vector on both sides. -/
private theorem four_small_binary_vectors_pair
    {f₁ f₂ f₃ f₄ : α →₀ ℕ}
    (hbin₁ : ∀ x, f₁ x ≤ 1) (hbin₂ : ∀ x, f₂ x ≤ 1)
    (hbin₃ : ∀ x, f₃ x ≤ 1) (hbin₄ : ∀ x, f₄ x ≤ 1)
    (hnon₁ : ∃ x, 0 < f₁ x) (hnon₂ : ∃ x, 0 < f₂ x)
    (hnon₃ : ∃ x, 0 < f₃ x) (hnon₄ : ∃ x, 0 < f₄ x)
    (hsmall₁ : ∀ {x y z}, 0 < f₁ x → 0 < f₁ y → 0 < f₁ z →
      x = y ∨ x = z ∨ y = z)
    (hsmall₂ : ∀ {x y z}, 0 < f₂ x → 0 < f₂ y → 0 < f₂ z →
      x = y ∨ x = z ∨ y = z)
    (hsmall₃ : ∀ {x y z}, 0 < f₃ x → 0 < f₃ y → 0 < f₃ z →
      x = y ∨ x = z ∨ y = z)
    (hsmall₄ : ∀ {x y z}, 0 < f₄ x → 0 < f₄ y → 0 < f₄ z →
      x = y ∨ x = z ∨ y = z)
    (heven : ∀ x, Even (f₁ x + f₂ x + f₃ x + f₄ x)) :
    (∀ x, f₁ x + f₂ x = f₃ x + f₄ x) ∨
      (∀ x, f₁ x + f₃ x = f₂ x + f₄ x) ∨
      (∀ x, f₁ x + f₄ x = f₂ x + f₃ x) := by
  by_contra hpair
  push Not at hpair
  obtain ⟨x, hx⟩ := hpair.1
  obtain ⟨y, hy⟩ := hpair.2.1
  obtain ⟨z, hz⟩ := hpair.2.2
  have pattern_x :
      (f₁ x = 1 ∧ f₂ x = 1 ∧ f₃ x = 0 ∧ f₄ x = 0) ∨
      (f₁ x = 0 ∧ f₂ x = 0 ∧ f₃ x = 1 ∧ f₄ x = 1) := by
    obtain ⟨k, hk⟩ := heven x
    have h₁ := hbin₁ x
    have h₂ := hbin₂ x
    have h₃ := hbin₃ x
    have h₄ := hbin₄ x
    omega
  have pattern_y :
      (f₁ y = 1 ∧ f₃ y = 1 ∧ f₂ y = 0 ∧ f₄ y = 0) ∨
      (f₁ y = 0 ∧ f₃ y = 0 ∧ f₂ y = 1 ∧ f₄ y = 1) := by
    obtain ⟨k, hk⟩ := heven y
    have h₁ := hbin₁ y
    have h₂ := hbin₂ y
    have h₃ := hbin₃ y
    have h₄ := hbin₄ y
    omega
  have pattern_z :
      (f₁ z = 1 ∧ f₄ z = 1 ∧ f₂ z = 0 ∧ f₃ z = 0) ∨
      (f₁ z = 0 ∧ f₄ z = 0 ∧ f₂ z = 1 ∧ f₃ z = 1) := by
    obtain ⟨k, hk⟩ := heven z
    have h₁ := hbin₁ z
    have h₂ := hbin₂ z
    have h₃ := hbin₃ z
    have h₄ := hbin₄ z
    omega
  /- A star among the three selected matching edges puts three distinct
  vertices in one support.  A triangle fills three supports with two
  vertices each; nonemptiness of the fourth support then overfills one of
  the first three.  The eight branches below are exactly these cases. -/
  rcases pattern_x with hxP | hxP <;>
    rcases pattern_y with hyP | hyP <;>
      rcases pattern_z with hzP | hzP
  · -- star at `f₁`
    have hxy : x ≠ y := by intro h; subst y; omega
    have hxz : x ≠ z := by intro h; subst z; omega
    have hyz : y ≠ z := by intro h; subst z; omega
    rcases hsmall₁ (x := x) (y := y) (z := z) (by omega) (by omega) (by omega) with h | h | h
    all_goals contradiction
  · -- triangle on `f₁,f₂,f₃`; `f₄` is the missing support
    obtain ⟨w, hw⟩ := hnon₄
    have hw₄ : f₄ w = 1 := by have := hbin₄ w; omega
    obtain hw₁ | hw₂ | hw₃ : 0 < f₁ w ∨ 0 < f₂ w ∨ 0 < f₃ w := by
      obtain ⟨k, hk⟩ := heven w
      have h₁ := hbin₁ w
      have h₂ := hbin₂ w
      have h₃ := hbin₃ w
      omega
    · have hxy : x ≠ y := by intro h; subst y; omega
      have hxw : x ≠ w := by intro h; subst w; omega
      have hyw : y ≠ w := by intro h; subst w; omega
      rcases hsmall₁ (x := x) (y := y) (z := w) (by omega) (by omega) hw₁ with h | h | h
      all_goals contradiction
    · have hxz : x ≠ z := by intro h; subst z; omega
      have hxw : x ≠ w := by intro h; subst w; omega
      have hzw : z ≠ w := by intro h; subst w; omega
      rcases hsmall₂ (x := x) (y := z) (z := w) (by omega) (by omega) hw₂ with h | h | h
      all_goals contradiction
    · have hyz : y ≠ z := by intro h; subst z; omega
      have hyw : y ≠ w := by intro h; subst w; omega
      have hzw : z ≠ w := by intro h; subst w; omega
      rcases hsmall₃ (x := y) (y := z) (z := w) (by omega) (by omega) hw₃ with h | h | h
      all_goals contradiction
  · -- triangle on `f₁,f₂,f₄`; `f₃` is missing
    obtain ⟨w, hw⟩ := hnon₃
    have hw₃ : f₃ w = 1 := by have := hbin₃ w; omega
    obtain hw₁ | hw₂ | hw₄ : 0 < f₁ w ∨ 0 < f₂ w ∨ 0 < f₄ w := by
      obtain ⟨k, hk⟩ := heven w
      have h₁ := hbin₁ w
      have h₂ := hbin₂ w
      have h₄ := hbin₄ w
      omega
    · have hxz : x ≠ z := by intro h; subst z; omega
      have hxw : x ≠ w := by intro h; subst w; omega
      have hzw : z ≠ w := by intro h; subst w; omega
      rcases hsmall₁ (x := x) (y := z) (z := w) (by omega) (by omega) hw₁ with h | h | h
      all_goals contradiction
    · have hxy : x ≠ y := by intro h; subst y; omega
      have hxw : x ≠ w := by intro h; subst w; omega
      have hyw : y ≠ w := by intro h; subst w; omega
      rcases hsmall₂ (x := x) (y := y) (z := w) (by omega) (by omega) hw₂ with h | h | h
      all_goals contradiction
    · have hyz : y ≠ z := by intro h; subst z; omega
      have hyw : y ≠ w := by intro h; subst w; omega
      have hzw : z ≠ w := by intro h; subst w; omega
      rcases hsmall₄ (x := y) (y := z) (z := w) (by omega) (by omega) hw₄ with h | h | h
      all_goals contradiction
  · -- star at `f₂`
    have hxy : x ≠ y := by intro h; subst y; omega
    have hxz : x ≠ z := by intro h; subst z; omega
    have hyz : y ≠ z := by intro h; subst z; omega
    rcases hsmall₂ (x := x) (y := y) (z := z) (by omega) (by omega) (by omega) with h | h | h
    all_goals contradiction
  · -- triangle on `f₁,f₃,f₄`; `f₂` is missing
    obtain ⟨w, hw⟩ := hnon₂
    have hw₂ : f₂ w = 1 := by have := hbin₂ w; omega
    obtain hw₁ | hw₃ | hw₄ : 0 < f₁ w ∨ 0 < f₃ w ∨ 0 < f₄ w := by
      obtain ⟨k, hk⟩ := heven w
      have h₁ := hbin₁ w
      have h₃ := hbin₃ w
      have h₄ := hbin₄ w
      omega
    · have hyz : y ≠ z := by intro h; subst z; omega
      have hyw : y ≠ w := by intro h; subst w; omega
      have hzw : z ≠ w := by intro h; subst w; omega
      rcases hsmall₁ (x := y) (y := z) (z := w) (by omega) (by omega) hw₁ with h | h | h
      all_goals contradiction
    · have hxy : x ≠ y := by intro h; subst y; omega
      have hxw : x ≠ w := by intro h; subst w; omega
      have hyw : y ≠ w := by intro h; subst w; omega
      rcases hsmall₃ (x := x) (y := y) (z := w) (by omega) (by omega) hw₃ with h | h | h
      all_goals contradiction
    · have hxz : x ≠ z := by intro h; subst z; omega
      have hxw : x ≠ w := by intro h; subst w; omega
      have hzw : z ≠ w := by intro h; subst w; omega
      rcases hsmall₄ (x := x) (y := z) (z := w) (by omega) (by omega) hw₄ with h | h | h
      all_goals contradiction
  · -- star at `f₃`
    have hxy : x ≠ y := by intro h; subst y; omega
    have hxz : x ≠ z := by intro h; subst z; omega
    have hyz : y ≠ z := by intro h; subst z; omega
    rcases hsmall₃ (x := x) (y := y) (z := z) (by omega) (by omega) (by omega) with h | h | h
    all_goals contradiction
  · -- star at `f₄`
    have hxy : x ≠ y := by intro h; subst y; omega
    have hxz : x ≠ z := by intro h; subst z; omega
    have hyz : y ≠ z := by intro h; subst z; omega
    rcases hsmall₄ (x := x) (y := y) (z := z) (by omega) (by omega) (by omega) with h | h | h
    all_goals contradiction
  · -- triangle on `f₂,f₃,f₄`; `f₁` is missing
    obtain ⟨w, hw⟩ := hnon₁
    have hw₁ : f₁ w = 1 := by have := hbin₁ w; omega
    obtain hw₂ | hw₃ | hw₄ : 0 < f₂ w ∨ 0 < f₃ w ∨ 0 < f₄ w := by
      obtain ⟨k, hk⟩ := heven w
      have h₂ := hbin₂ w
      have h₃ := hbin₃ w
      have h₄ := hbin₄ w
      omega
    · have hyz : y ≠ z := by intro h; subst z; omega
      have hyw : y ≠ w := by intro h; subst w; omega
      have hzw : z ≠ w := by intro h; subst w; omega
      rcases hsmall₂ (x := y) (y := z) (z := w) (by omega) (by omega) hw₂ with h | h | h
      all_goals contradiction
    · have hxz : x ≠ z := by intro h; subst z; omega
      have hxw : x ≠ w := by intro h; subst w; omega
      have hzw : z ≠ w := by intro h; subst w; omega
      rcases hsmall₃ (x := x) (y := z) (z := w) (by omega) (by omega) hw₃ with h | h | h
      all_goals contradiction
    · have hxy : x ≠ y := by intro h; subst y; omega
      have hxw : x ≠ w := by intro h; subst w; omega
      have hyw : y ≠ w := by intro h; subst w; omega
      rcases hsmall₄ (x := x) (y := y) (z := w) (by omega) (by omega) hw₄ with h | h | h
      all_goals contradiction

/-- Four positive squarefree integers with at most two (and at least one)
prime factors each have equal pair-products in one of the three possible
pairings whenever their total product is a square. -/
theorem small_squarefree_pairing {a b c d : ℕ}
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d)
    (ha : IsPrimeOrSquarefreeSemiprime a)
    (hb : IsPrimeOrSquarefreeSemiprime b)
    (hc : IsPrimeOrSquarefreeSemiprime c)
    (hd : IsPrimeOrSquarefreeSemiprime d)
    (hsquare : IsSquare (a * b * c * d)) :
    a * b = c * d ∨ a * c = b * d ∨ a * d = b * c := by
  have ha_ne : a ≠ 0 := Nat.ne_of_gt ha0
  have hb_ne : b ≠ 0 := Nat.ne_of_gt hb0
  have hc_ne : c ≠ 0 := Nat.ne_of_gt hc0
  have hd_ne : d ≠ 0 := Nat.ne_of_gt hd0
  have hab_ne : a * b ≠ 0 := Nat.mul_ne_zero ha_ne hb_ne
  have habc_ne : a * b * c ≠ 0 := Nat.mul_ne_zero hab_ne hc_ne
  have hfac : (a * b * c * d).factorization =
      a.factorization + b.factorization + c.factorization + d.factorization := by
    rw [Nat.factorization_mul habc_ne hd_ne,
      Nat.factorization_mul hab_ne hc_ne, Nat.factorization_mul ha_ne hb_ne]
  obtain ⟨r, hr⟩ := hsquare.exists_sq
  have heven : ∀ p, Even
      (a.factorization p + b.factorization p +
        c.factorization p + d.factorization p) := by
    intro p
    refine ⟨r.factorization p, ?_⟩
    have hp := congrArg (fun f : ℕ →₀ ℕ => f p)
      (hfac.symm.trans (hr ▸ Nat.factorization_pow r 2))
    simpa [add_assoc, two_mul] using hp
  have hcarda_pos : 0 < a.factorization.support.card := by
    rw [Nat.support_factorization]
    rcases ha.2 with h | h <;> omega
  have hcardb_pos : 0 < b.factorization.support.card := by
    rw [Nat.support_factorization]
    rcases hb.2 with h | h <;> omega
  have hcardc_pos : 0 < c.factorization.support.card := by
    rw [Nat.support_factorization]
    rcases hc.2 with h | h <;> omega
  have hcardd_pos : 0 < d.factorization.support.card := by
    rw [Nat.support_factorization]
    rcases hd.2 with h | h <;> omega
  have hcarda_le : a.factorization.support.card ≤ 2 := by
    rw [Nat.support_factorization]
    rcases ha.2 with h | h <;> omega
  have hcardb_le : b.factorization.support.card ≤ 2 := by
    rw [Nat.support_factorization]
    rcases hb.2 with h | h <;> omega
  have hcardc_le : c.factorization.support.card ≤ 2 := by
    rw [Nat.support_factorization]
    rcases hc.2 with h | h <;> omega
  have hcardd_le : d.factorization.support.card ≤ 2 := by
    rw [Nat.support_factorization]
    rcases hd.2 with h | h <;> omega
  have hpairs := four_small_binary_vectors_pair
    (f₁ := a.factorization) (f₂ := b.factorization)
    (f₃ := c.factorization) (f₄ := d.factorization)
    ha.1.natFactorization_le_one hb.1.natFactorization_le_one
    hc.1.natFactorization_le_one hd.1.natFactorization_le_one
    (support_nonempty_of_card_pos hcarda_pos)
    (support_nonempty_of_card_pos hcardb_pos)
    (support_nonempty_of_card_pos hcardc_pos)
    (support_nonempty_of_card_pos hcardd_pos)
    (fun hx hy hz => no_three_of_support_card_le_two hcarda_le hx hy hz)
    (fun hx hy hz => no_three_of_support_card_le_two hcardb_le hx hy hz)
    (fun hx hy hz => no_three_of_support_card_le_two hcardc_le hx hy hz)
    (fun hx hy hz => no_three_of_support_card_le_two hcardd_le hx hy hz)
    heven
  rcases hpairs with hpair | hpair | hpair
  · left
    apply Nat.eq_of_factorization_eq hab_ne (Nat.mul_ne_zero hc_ne hd_ne)
    intro p
    rw [Nat.factorization_mul ha_ne hb_ne, Nat.factorization_mul hc_ne hd_ne]
    exact hpair p
  · right; left
    apply Nat.eq_of_factorization_eq (Nat.mul_ne_zero ha_ne hc_ne)
      (Nat.mul_ne_zero hb_ne hd_ne)
    intro p
    rw [Nat.factorization_mul ha_ne hc_ne, Nat.factorization_mul hb_ne hd_ne]
    exact hpair p
  · right; right
    apply Nat.eq_of_factorization_eq (Nat.mul_ne_zero ha_ne hd_ne)
      (Nat.mul_ne_zero hb_ne hc_ne)
    intro p
    rw [Nat.factorization_mul ha_ne hd_ne, Nat.factorization_mul hb_ne hc_ne]
    exact hpair p

/-- Among a sorted positive quadruple, either of the two non-required
pairings can only be equal when cancellation collapses it to the required
outside-versus-inside pairing. -/
theorem sorted_pairing_forces_outside {a b c d : ℕ}
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hpair : a * b = c * d ∨ a * c = b * d ∨ a * d = b * c) :
    a * d = b * c := by
  rcases hpair with hpair | hpair | hpair
  · have hac : a = c := by
      apply le_antisymm (hab.trans hbc)
      by_contra hnot
      have haclt : a < c := Nat.lt_of_not_ge hnot
      have hlt : a * b < c * d :=
        (Nat.mul_lt_mul_of_pos_right haclt hb0).trans_le
          (Nat.mul_le_mul_left c (hbc.trans hcd))
      omega
    subst c
    have hbd : b = d := Nat.eq_of_mul_eq_mul_left ha0 hpair
    subst d
    simp [Nat.mul_comm]
  · have hab_eq : a = b := by
      apply le_antisymm hab
      by_contra hnot
      have hablt : a < b := Nat.lt_of_not_ge hnot
      have hlt : a * c < b * d :=
        (Nat.mul_lt_mul_of_pos_right hablt hc0).trans_le
          (Nat.mul_le_mul_left b hcd)
      omega
    subst b
    have hcd_eq : c = d := Nat.eq_of_mul_eq_mul_left ha0 hpair
    subst d
    rfl
  · exact hpair

end OMA.SemiprimeRigidity

open OMA.SemiprimeRigidity

private theorem semiprime_rigidity : OMA.SemiprimeConstruction.H2 := by
  intro p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ hp₁ hq₁ h₁ hp₂ hq₂ h₂ hp₃ hq₃ h₃ hp₄ hq₄ h₄ hab hbc hcd hs
  have ha := Nat.mul_pos hp₁.pos hq₁.pos
  have hb := Nat.mul_pos hp₂.pos hq₂.pos
  have hc := Nat.mul_pos hp₃.pos hq₃.pos
  have hd := Nat.mul_pos hp₄.pos hq₄.pos
  apply sorted_pairing_forces_outside ha hb hc hd hab hbc hcd
  exact small_squarefree_pairing ha hb hc hd (of_distinct_primes hp₁ hq₁ h₁)
    (of_distinct_primes hp₂ hq₂ h₂) (of_distinct_primes hp₃ hq₃ h₃)
    (of_distinct_primes hp₄ hq₄ h₄) hs
