import FormalConjectures.Arxiv.«2605.12342».Conjecture1

/- The carrier proof is due to @jlgmaarav, shortened by @mnewlin and @xterLeVrai.
The finite certificate uses the incumbent's six-element carrier, while the final contradiction shares one local closure argument across all four parity cases. -/
open Equiv Equiv.Perm Arxiv.«2605.12342»

private abbrev G := Perm (Fin 3) × Perm (Fin 3)
private abbrev S (x : G) (a : ℤˣ) := sign x.1 = a ∧ sign x.2 = a
private def t (r a : G) : List G := [1,a,a*a,r,r*a,r*a*a]

set_option maxRecDepth 4096 in
private theorem c : ∀ r a : G, S r (-1) → S a 1 →
    (t r a).all (fun x => decide (x⁻¹ ∈ t r a)) = true ∧
    (t r a).all (fun x => (t r a).all (fun y => decide (x*y ∈ t r a))) = true ∧
    ∃ b : G, S b 1 ∧ b ∉ t r a := by decide +kernel

private lemma m {x : G} : x ∈ gammaSubgroup 3 3 ↔ sign x.1 = sign x.2 := by
  simp [gammaSubgroup, signDiffHom, mul_eq_one_iff_eq_inv]

private lemma s (x : gammaSubgroup 3 3) : S x.val 1 ∨ S x.val (-1) := by
  have hx := m.mp x.property
  cases Int.units_eq_one_or (sign x.val.1) <;> simp_all [S]

theorem OMA.solution : type_of% @Arxiv.«2605.12342».conjecture_1.variants.rank_3_3 := by
  intro u v h
  have P (L : Subgroup G) (hu : u.val ∈ L) (hv : v.val ∈ L) (b : gammaSubgroup 3 3) : b.val ∈ L :=
    (Subgroup.closure_le (K := L.comap (gammaSubgroup 3 3).subtype)).2
      (by rintro x (rfl|rfl) <;> assumption) (h ▸ Subgroup.mem_top b)
  have K (r a : G) (hr : S r (-1)) (ha : S a 1) (hu : u.val ∈ t r a) (hv : v.val ∈ t r a) : False := by
    obtain ⟨hi,hm,b,hb,hn⟩ := c r a hr ha
    simp only [List.all_eq_true,decide_eq_true_eq] at hi hm
    exact hn (P {
      carrier := {x | x ∈ t r a}
      one_mem' := by simp [t]
      mul_mem' := fun {_ _} hx hy => hm _ hx _ hy
      inv_mem' := fun {_} hx => hi _ hx } hu hv ⟨b,m.mpr (hb.1.trans hb.2.symm)⟩)
  rcases s u with hu|hu <;> rcases s v with hv|hv
  · obtain ⟨b,hb⟩ := (by decide : ∃ r : G, S r (-1))
    have e : sign b.1 = 1 := P ((sign.comp (MonoidHom.fst _ _)).ker) hu.1 hv.1
      ⟨b,m.mpr (hb.1.trans hb.2.symm)⟩
    exact (by decide : (1 : ℤˣ) ≠ -1) (e.symm.trans hb.1)
  · apply K _ _ hv hu <;> simp [t]
  · apply K _ _ hu hv <;> simp [t]
  · have ha : S (u.val⁻¹ * v.val) 1 := by simp [S,Equiv.Perm.sign_mul,hu.1,hu.2,hv.1,hv.2]
    apply K _ _ hu ha <;> simp [t]
